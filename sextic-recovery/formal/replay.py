"""Offline S2 replay. Builds into a unique temporary directory, not the packet."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
SOURCES = (
    "Sextic",
    "Rows",
    "Remainders",
    "Assemble",
    "Pivots",
    "Points",
    "Heat",
    "Prefix",
    "Certificates",
    "SwitchRows",
    "Switches",
    "Cases",
    "Classification",
    "Match",
    "Exceptional",
    "RealShift",
    "RealData",
    "RealWitness",
    "Simple",
    "Recovery",
    "Fibres",
    "S2Audit",
)
LIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
LEAN = "6a10ac8c22beadecabdbb0919c2b50214762f91d"
S1_PIN = "ae49c79b9a498614ac7c34cef44484f3eaf415ce1ba2e351807c055b5a0739c7"


def require(ok, what):
    if not ok:
        raise SystemExit("FAIL: "+what)


def run(*cmd, env=None, cwd=ROOT):
    r = subprocess.run(cmd, cwd=cwd, env=env, timeout=720, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(not r.returncode, r.stdout or str(cmd))
    return r.stdout.strip()


def check_archive(opts):
    files = {s+".lean" for s in SOURCES}
    files.update(["README.md", "controls.py", "checks.txt", "axioms.txt", "replay.py"])
    missing = files.copy()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ", 1)
        require(name in missing, "duplicate or unexpected path "+name)
        missing.remove(name)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == expected, name)
    require(not missing, "incomplete payload")
    if opts.packet:
        with zipfile.ZipFile(opts.packet) as z:
            require(sorted(z.namelist()) == sorted(files | {"SHA256SUMS"}), "archive inventory")
            for name in z.namelist():
                require(z.read(name) == (ROOT/name).read_bytes(), "archive: "+name)
    print('S2 inventory PASS', flush=True)


def check_pin(opts):
    if opts.s1:
        require(hashlib.sha256(opts.s1.read_bytes()).hexdigest() == S1_PIN, "S1 ZIP digest")
        print("S1 ZIP pin PASS", flush=True)


def audit(out):
    names = []
    for name in SOURCES:
        body = (ROOT/(name+".lean")).read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", body), name)
        names += re.findall(r"^(?:theorem|lemma) (\S+)", body, re.M)
    require(len(names) == len(set(names)) == 116, "theorem inventory")
    require(out == (ROOT/"axioms.txt").read_text(encoding="utf-8").strip(), "axiom transcript")
    reports = re.findall(r"'Sextic\.(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", out)
    require([name for name, _ in reports] == names, "audit coverage")
    for name, deps in reports:
        require({s.strip() for s in deps.split(",") if s.strip()} <=
                {"propext", "Classical.choice", "Quot.sound"}, "axioms: "+name)
    print(f"{len(names)} declarations, standard axioms only: PASS", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", type=Path)
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--s1", type=Path, help="optional frozen S1 archive; not a build dependency")
    ap.add_argument("--packet", type=Path)
    ap.add_argument("--files-only", action="store_true", help="hashes and arithmetic only; no compilation")
    opts = ap.parse_args()
    check_archive(opts)
    check_pin(opts)
    require(run(sys.executable, "-B", "controls.py") ==
            (ROOT/"checks.txt").read_text(encoding="utf-8").strip(), "exact controls")
    print("Arithmetic controls PASS", flush=True)
    audit((ROOT/"axioms.txt").read_text(encoding="utf-8").strip())
    if opts.files_only:
        return
    require(opts.lean and opts.packages, "supply --lean and --packages for a full replay")
    build(opts)


def build(opts):
    binary, packages = opts.lean.resolve(), opts.packages.resolve()
    require(run("git", "-C", packages/"mathlib", "rev-parse", "HEAD") == LIB, "Mathlib revision")
    version = run(binary, "--version")
    require(LEAN in version and "4.34.0-rc2" in version, "Lean version or commit")
    libs = [d/".lake/build/lib/lean" for d in sorted(packages.iterdir())]
    with tempfile.TemporaryDirectory(prefix="CJ-S2-replay-") as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join([tmp]+[str(p) for p in libs if p.is_dir()]))
        work = Path(tmp)
        for name in SOURCES:
            file = name+".lean"
            (work/file).write_bytes((ROOT/file).read_bytes())
            print("Lean: S2", name, flush=True)
            out = run(binary, "-j1", "-M5600", "-o", name+".olean", file, env=env, cwd=work)
            if name == "S2Audit":
                audit(out)
            else:
                require(not out, name+": "+out)
    print("S2 Lean replay PASS")


if __name__ == "__main__":
    main()
