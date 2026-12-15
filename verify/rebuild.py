"""Rebuild the LargeSieve source closure using only the pinned dependency packages."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from check_export_types import (
    LEAN_COMMIT, REFERENCE, TYPES, audited_types, sha256, verify_manifest,
)


ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MERTENS = "Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens"
MERTENS_SHA256 = "66e6c049eb49ffe5575475818e2eb8e38365c7be3febef1573a12299d7b22bed"
LOCK = "SOURCE_LOCK.json"
AXIOM_LIST = "[propext, Classical.choice, Quot.sound]"
REPORTS = ("Audit.log", "WholeAudit.log", "passed.log", "modules.txt", REFERENCE)


def source_name(module):
    return module.replace(".", "/") + ".lean"


def dependencies(src, vendor=None):
    """Read the flat local import graph plus the single vendored Mertens module."""
    order = {}
    visiting = set()

    def visit(module):
        if module in order:
            return
        if module in visiting:
            raise ValueError(f"Cyclic import at {module}")
        visiting.add(module)
        file = vendor if module == MERTENS and vendor else src / source_name(module)
        imports = []
        for line in file.read_text("utf-8-sig").splitlines():
            match = re.fullmatch(r"\s*import\s+([A-Za-z0-9_.]+)\s*(?:--.*)?", line)
            if not match:
                if re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+", line):
                    raise ValueError(f"Unsupported import syntax in {module}: {line.strip()}")
                continue
            dep = match[1]
            if dep.split(".")[0] in {"Mathlib", "Lean", "Std", "Init", "Batteries"}:
                continue
            if "." in dep and dep != MERTENS:
                raise ValueError(f"Unknown external dependency {dep}")
            visit(dep)
            imports.append(dep)
        visiting.remove(module)
        order[module] = imports

    visit("Audit")
    if "Main" not in order["Audit"] or MERTENS not in order.get("CovMertens", []):
        raise ValueError("Expected Audit importing Main and CovMertens importing upstream Mertens")
    return order


def revisions(project):
    if (project / "lean-toolchain").read_text("utf-8-sig").strip() != TOOLCHAIN:
        raise ValueError(f"Expected {TOOLCHAIN}")
    packages = json.loads((project / "lake-manifest.json").read_text("utf-8-sig"))["packages"]
    result = {}
    for item in packages:
        name = item["name"]
        if (not re.fullmatch(r"[a-zA-Z0-9_-]+", name) or name in result
                or not re.fullmatch("[a-f0-9]{40}", item["rev"])):
            raise ValueError(f"Invalid dependency pin for {name}")
        result[name] = item["rev"]
    if result.get("mathlib") != MATHLIB:
        raise ValueError(f"Expected Mathlib revision {MATHLIB}")
    return result


def source_lock(src, order, project, audit, vendor=None):
    sources = {}
    for name in order:
        relative = source_name(name)
        path = vendor if name == MERTENS and vendor else src / relative
        sources["src/" + relative] = sha256(path)
    if sources["src/" + source_name(MERTENS)] != MERTENS_SHA256:
        raise ValueError("Unexpected upstream Mertens source")
    return {
        "lean": LEAN_COMMIT,
        "toolchain": TOOLCHAIN,
        "packages": revisions(project),
        "targets": list(TYPES),
        "imports": order,
        "order": list(order),
        "sources": sources,
        "WholeAudit.lean": sha256(audit),
    }


def lean_env(project, out):
    packages = project / ".lake/packages"
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise FileNotFoundError("The pinned Mathlib must already be built")
    paths = [out, *(packages / name / ".lake/build/lib/lean" for name in revisions(project))]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, paths)))
    env.pop("LEAN_SRC_PATH", None)
    return env


def audit_logs(out, order):
    if (out / "modules.txt").read_text("utf-8").splitlines() != list(order):
        raise ValueError("Module order changed")
    if (out / "passed.log").read_text("utf-8").splitlines() != [*order, "WholeAudit"]:
        raise ValueError("Incomplete build log")
    audit = " ".join((out / "Audit.log").read_text("utf-8-sig").split())
    whole = (out / "WholeAudit.log").read_text("utf-8-sig").strip().splitlines()
    for name in TYPES:
        if audit.count(f"'{name}' depends on axioms: {AXIOM_LIST}") != 1:
            raise ValueError(f"Missing or unexpected #print axioms report for {name}")
        if whole.count(f"Checked theorem {name}") != 1:
            raise ValueError(f"Missing theorem audit for {name}")
    reports = [line.split()[2:] for line in whole if line.startswith("Audited modules ")]
    if len(reports) != 1 or sorted(reports[0]) != sorted(order):
        raise ValueError("WholeAudit inventory differs from the source closure")
    if f"Axiom union {AXIOM_LIST}" not in whole or whole[-1] != "WholeAudit passed":
        raise ValueError("Incomplete WholeAudit log")
    return audited_types(out / REFERENCE)


def compile_sources(src, audit, order, project, bin_dir, out, vendor=None):
    env = lean_env(project, out)
    lean = shutil.which("lean", path=str(bin_dir) if bin_dir else None)
    if not lean:
        raise FileNotFoundError("Select Lean 4.36.0 with --bin")
    lean = Path(lean).resolve()
    version = subprocess.check_output([lean, "--version"], cwd=out, env=env, encoding="utf-8")
    if "version 4.36.0," not in version or LEAN_COMMIT not in version:
        raise ValueError("Expected the pinned Lean 4.36.0 release")
    print(version.strip(), flush=True)
    (out / "modules.txt").write_bytes(("\n".join(order) + "\n").encode("ascii"))
    upstream = [lean, "-j1", "-M8192", "--tstack=65536"]
    strict = [*upstream, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
              "-DwarningAsError=true"]
    for pos, name in enumerate([*order, "WholeAudit"], start=1):
        print(f"[{pos}/{len(order)+1}] {name}", flush=True)
        if name == "WholeAudit":
            cmd = [*strict, "-R", audit.parent, audit]
        else:
            relative = source_name(name)
            artifact = (out / relative).with_suffix(".olean")
            artifact.parent.mkdir(parents=True, exist_ok=True)
            root = project if name == MERTENS and vendor else src
            flags = upstream if name == MERTENS else strict
            cmd = [*flags, "-R", root, "-o", artifact, root / relative]
        log = out / (name + ".log")
        with log.open("wb") as stream:
            result = subprocess.run(cmd, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f"{name} failed, see {log}")
        with (out / "passed.log").open("a", encoding="ascii", newline="\n") as stream:
            stream.write(name + "\n")
    return audit_logs(out, order)


def build(src, audit, project, bin_dir, out, vendor=None, expected=None):
    order = dependencies(src, vendor)
    lock = source_lock(src, order, project, audit, vendor)
    if expected is not None and lock != expected:
        raise ValueError("Sources, imports or dependency pins differ from SOURCE_LOCK.json")
    if out is None:
        out = Path(tempfile.mkdtemp(prefix="large-sieve-build-"))
    else:
        out.mkdir(parents=True, exist_ok=False)
    print(f"Output {out}", flush=True)
    started = time.monotonic()
    signatures = compile_sources(src, audit, order, project, bin_dir, out, vendor)
    if source_lock(src, order, project, audit, vendor) != lock:
        raise ValueError("Sources or pins changed during compilation")
    (out / LOCK).write_text(json.dumps(lock, sort_keys=True, indent=2) + "\n", encoding="ascii")
    print(f"Audited {len(order)} modules in {time.monotonic() - started:.1f} s", flush=True)
    return signatures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True, help="Lake project with built packages")
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--out", type=Path, help="New directory for oleans and audit logs")
    args = parser.parse_args()
    manifest = verify_manifest(ROOT)
    lock = json.loads((ROOT / LOCK).read_text("ascii"))
    required = {*lock["sources"], LOCK, "lean-toolchain", "lake-manifest.json", "WholeAudit.lean",
                "rebuild.py", "check_export_types.py", REFERENCE}
    if not required.issubset(manifest) or revisions(ROOT) != lock["packages"]:
        raise ValueError("Incomplete source manifest or mismatched package pins")
    actual = build(ROOT / "src", ROOT / "WholeAudit.lean", args.project.resolve(),
                   args.bin.resolve() if args.bin else None,
                   args.out.resolve() if args.out else None, expected=lock)
    if actual != audited_types(ROOT / REFERENCE):
        raise ValueError("Rebuilt statements differ from the packaged type reference")
    print("REBUILD PASSED")


if __name__ == "__main__":
    main()
