"""Verify the release manifest, and optionally run the independent exact controls."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path, PurePosixPath
import os
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
NAMES = ("multiplicity", "separation", "splitting", "leading")


def verify():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if not re.fullmatch(r"[A-Za-z0-9_./-]+", name):
            raise ValueError(name)
        path = ROOT / PurePosixPath(name)
        if name in seen or path.resolve() != path or not path.is_relative_to(ROOT):
            raise ValueError(name)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("Hash mismatch: " + name)
        seen.add(name)
    files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file()}
    if files != seen | {"SHA256SUMS"}:
        raise ValueError("File list mismatch: run in a fresh extraction")
    print(f"PASS {len(seen)} file hashes and exact inventory.", flush=True)


def controls():
    flags = 0
    if os.name == "nt":
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
    elif hasattr(os, "nice"):
        os.nice(5)
    with tempfile.TemporaryDirectory(prefix="quartic-checks-") as tmp:
        for name in NAMES:
            script = ROOT / "checks" / (name + ".py")
            run = subprocess.run([sys.executable, "-B", str(script)], check=True,
                                 capture_output=True, text=True, encoding="utf-8",
                                 timeout=300, cwd=tmp, creationflags=flags)
            if run.stdout != script.with_suffix(".txt").read_text(encoding="utf-8"):
                raise RuntimeError("Output mismatch: " + name)
            print(f"PASS {name}\n{run.stdout}", end="", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--controls", action="store_true", help="Also run the four SymPy scripts")
    args = parser.parse_args()
    verify()
    if args.controls:
        controls()
