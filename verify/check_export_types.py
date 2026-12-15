"""Check Lean 4.36 NDJSON declarations without loading Lean or the proof terms."""
import argparse
from array import array
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re


LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPORT = Path(__file__).resolve().with_name("large-sieve-export.jsonl")
REFERENCE = "audited-types.jsonl"
TYPES = (
    "LargeSieve.first_hit_lower",
    "LargeSieve.first_hit_liminf",
    "LargeSieve.first_hit_quantitative",
    "LargeSieve.first_hit_cover",
)
EXPR_ID = re.compile(rb'[{,]"ie":(\d+)[,}]')


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def read_manifest(directory):
    manifest = {}
    for line in (directory / "SHA256SUMS").read_text("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if (name in manifest or not re.fullmatch("[0-9a-f]{64}", digest)
                or not re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*", name)
                or any(part in (".", "..") for part in name.split("/"))):
            raise ValueError(f"Invalid SHA256SUMS entry for {name}")
        manifest[name] = digest
    return manifest


def verify_manifest(directory):
    manifest = read_manifest(directory)
    if not manifest or "SHA256SUMS" in manifest:
        raise ValueError("Invalid manifest")
    for name, digest in manifest.items():
        if sha256(directory / name) != digest:
            raise ValueError(f"SHA256 mismatch for {name}")
    return manifest


def expected_digest(path, supplied=None):
    sidecar = path.with_suffix(".sha256")
    if sidecar.is_file():
        fields = sidecar.read_text("ascii").strip().split(maxsplit=1)
        if len(fields) != 2 or fields[1] != path.name:
            raise ValueError("Digest file must identify the selected export")
        if supplied and supplied.lower() != fields[0].lower():
            raise ValueError("Explicit digest disagrees with digest file")
        supplied = fields[0]
    if not supplied or not re.fullmatch("[0-9a-fA-F]{64}", supplied):
        raise ValueError("Expected a SHA-256 sidecar or --sha256")
    return supplied.lower()


class ExpressionIndex:
    """Keep byte offsets for proof-sized DAGs and decode only the statement subtrees."""

    def __init__(self):
        self.names = [()]
        self.levels = [("zero", None)]
        self.offsets = array("Q")

    def add(self, line, offset):
        if b'"ie":' in line:
            match = EXPR_ID.search(line)
            if not match or int(match[1]) != len(self.offsets):
                raise ValueError(f"Unexpected expression index at byte {offset}")
            self.offsets.append(offset)
            return None
        record = json.loads(line)
        if "in" in record:
            if record["in"] != len(self.names):
                raise ValueError("Unexpected name index")
            part = record.get("str", record.get("num"))
            suffix = part["str"] if "str" in part else part["i"]
            self.names.append(self.names[part["pre"]] + (suffix,))
            return None
        if "il" in record:
            if record.pop("il") != len(self.levels):
                raise ValueError("Unexpected universe index")
            (item,) = record.items()
            self.levels.append(item)
            return None
        return record

    def type_digest(self, stream, root, params):
        # Name indices and expression sharing depend on export order. Replace them
        # by structural data with de Bruijn indices.
        if params != []:
            raise ValueError("The four targets must have no universe parameters")
        @lru_cache(None)
        def level(i):
            if type(i) is not int or not 0 <= i < len(self.levels):
                raise ValueError(f"Invalid universe reference {i}")
            kind, data = self.levels[i]
            if kind == "param":
                raise ValueError("Unexpected universe parameter in a target type")
            if kind == "succ":
                return kind, level(data)
            if kind in ("max", "imax"):
                return kind, level(data[0]), level(data[1])
            if kind == "zero":
                return kind
            raise ValueError(f"Unknown universe {kind}")

        @lru_cache(None)
        def expr(i):
            if type(i) is not int or not 0 <= i < len(self.offsets):
                raise ValueError(f"Invalid expression reference {i}")
            stream.seek(self.offsets[i])
            record = json.loads(stream.readline())
            if record.pop("ie") != i:
                raise ValueError(f"Invalid expression reference {i}")
            ((kind, data),) = record.items()
            if kind == "const":
                return kind, self.names[data["name"]], [level(u) for u in data["us"]]
            if kind == "app":
                return kind, expr(data["fn"]), expr(data["arg"])
            if kind in ("forallE", "lam"):
                return kind, data["binderInfo"], expr(data["type"]), expr(data["body"])
            if kind == "letE":
                return kind, expr(data["type"]), expr(data["value"]), expr(data["body"])
            if kind == "proj":
                return kind, self.names[data["typeName"]], data["idx"], expr(data["struct"])
            if kind == "sort":
                return kind, level(data)
            if kind in ("natVal", "strVal", "bvar"):
                return kind, data
            raise ValueError(f"Unsupported expression {kind}")

        encoded = json.dumps([len(params), expr(root)], separators=(",", ":")).encode("ascii")
        return hashlib.sha256(encoded).hexdigest()


def audited_types(path):
    """Read the expressions written by WholeAudit after checking the four examples."""
    index = ExpressionIndex()
    entries = {}
    with path.open("rb") as stream:
        offset = 0
        for line in stream:
            record = index.add(line, offset)
            offset += len(line)
            if record is not None:
                name = record["checked"]
                if name not in TYPES or name in entries:
                    raise ValueError(f"Unexpected audited theorem {name}")
                entries[name] = record
        if set(entries) != set(TYPES):
            raise ValueError("Incomplete type reference")
        return {name: index.type_digest(stream, entry["type"], entry["levelParams"])
                for name, entry in entries.items()}


def inspect_export(path, supplied=None):
    expected = expected_digest(path, supplied)
    reference = path.with_name(REFERENCE)
    reference_hash = sha256(reference)
    if (path.parent / "SHA256SUMS").is_file():
        manifest = read_manifest(path.parent)
        if manifest.get(path.name) != expected or manifest.get(REFERENCE) != reference_hash:
            raise ValueError("Export or audited types disagree with SHA256SUMS")
    signatures = audited_types(reference)
    digest = hashlib.sha256()
    index = ExpressionIndex()
    axioms = set()
    targets = {}
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        if (meta["lean"]["version"] != "4.36.0" or meta["lean"]["githash"] != LEAN_COMMIT
                or meta["format"]["version"] != "3.1.0"):
            raise ValueError("Expected Lean 4.36.0, format 3.1.0")
        offset = len(header)
        for line in stream:
            digest.update(line)
            record = index.add(line, offset)
            offset += len(line)
            if record is None:
                continue
            if "axiom" in record:
                entry = record["axiom"]
                name = ".".join(map(str, index.names[entry["name"]]))
                if name not in AXIOMS or name in axioms or entry["isUnsafe"]:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            elif "thm" in record:
                entry = record["thm"]
                parts = index.names[entry["name"]]
                if len(parts) != 2 or parts[0] != "LargeSieve":
                    continue
                name = f"LargeSieve.{parts[1]}"
                if name in TYPES:
                    if (name in targets or type(entry["value"]) is not int
                            or not 0 <= entry["value"] < len(index.offsets)):
                        raise ValueError(f"Duplicate or invalid theorem {name}")
                    targets[name] = entry
        if digest.hexdigest() != expected:
            raise ValueError(f"Export SHA256 mismatch: {digest.hexdigest()}")
        if axioms != AXIOMS or targets.keys() != signatures.keys():
            raise ValueError(f"Missing axioms {AXIOMS - axioms} or theorems {signatures.keys() - targets.keys()}")
        for name, required in signatures.items():
            entry = targets[name]
            actual = index.type_digest(stream, entry["type"], entry["levelParams"])
            if actual != required:
                raise ValueError(f"Type mismatch for {name}: {actual}")
            print(f"TYPE {name} {actual}")
    print(f"REFERENCE {reference_hash}")
    print("Axioms " + ", ".join(sorted(axioms)))
    print(f"SHA256 {expected}", flush=True)
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, default=EXPORT)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    inspect_export(args.file, args.sha256)
