"""Verify the LargeSieve export and replay it in an empty working directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_export_types import EXPORT, LEAN_COMMIT, inspect_export, sha256, verify_manifest


ACCEPTED = "Lean default kernel accepts the solution"


def replay(path, bin_dir, expected):
    checker = shutil.which("leanchecker", path=str(bin_dir.resolve()) if bin_dir else None)
    if not checker:
        raise FileNotFoundError("Use --bin to select the Lean 4.36.0 bin directory")
    checker = Path(checker).resolve()
    lean = checker.with_name("lean" + checker.suffix)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SRC_PATH", None)
    with tempfile.TemporaryDirectory(prefix="large-sieve-") as empty:
        version = subprocess.check_output(
            [lean, "--version"], cwd=empty, env=env, text=True, encoding="utf-8"
        ).strip()
        if "version 4.36.0," not in version or LEAN_COMMIT not in version:
            raise ValueError("Expected the pinned Lean 4.36.0 release")
        print(version)
        print("Empty cwd, LEAN_PATH unset, LEAN_NUM_THREADS=1", flush=True)
        result = subprocess.run(
            [checker, "--from-export", path], cwd=empty, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8",
        )
        print(result.stdout, end="")
        result.check_returncode()
        if result.stdout.splitlines().count(ACCEPTED) != 1:
            raise RuntimeError("Missing unique kernel acceptance line")
    if sha256(path) != expected:
        raise RuntimeError("Export changed during replay")
    print(f"REPLAY PASSED {expected}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, default=EXPORT)
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--sha256", help="Expected digest, checked against any sidecar")
    parser.add_argument("--verify-all", action="store_true", help="Check every SHA256SUMS entry")
    parser.add_argument("--inspect-only", action="store_true", help="Skip kernel replay")
    args = parser.parse_args()
    path = args.file.resolve(strict=True)
    if args.verify_all:
        manifest = verify_manifest(path.parent)
        print(f"Verified {len(manifest)} files from SHA256SUMS", flush=True)
    expected = inspect_export(path, args.sha256)
    if not args.inspect_only:
        replay(path, args.bin, expected)


if __name__ == "__main__":
    main()
