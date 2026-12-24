"""Paper nine: offline verification, no access to the source archives required."""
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
FORMAL = ROOT / 'formal'
CHECKS = ROOT / 'checks'
LIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
LEAN = "6a10ac8c22beadecabdbb0919c2b50214762f91d"
STAGES = (
    (2, 24, "MovingCentre"),
    (3, 89, "Variation Family Readout Time Evolution Catalan Rank Audit"),
    (4, 68, "LogChart Regularity Marked MixedDerivative Displacement Assembly Nonuniqueness Threshold I4Audit"),
    (5, 79, "Coordinates RowLaws Quadratic Alignment Extension Classification FixedSource Gaussian Parameters I5Audit"),
)
EXAMPLES = (
    ("exact.py",), ("critical.py",), ("roundtrip.py",),
    ("inverse.py", "6", "0", "-60", "0", "0", "960"),
)


def require(ok, note):
    if not ok:
        raise SystemExit("FAIL: " + note)


def run(*cmd, cwd=ROOT, env=None):
    r = subprocess.run(cmd, cwd=cwd, env=env, timeout=300, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(not r.returncode, r.stdout or str(cmd))
    return r.stdout.strip()


def inventory(packet):
    expected = {"README.md", "PROVENANCE.md", "paper-nine.tex", "paper-nine.pdf", "verify.py"}
    for stage, _, group in STAGES:
        expected.update("formal/"+s+".lean" for s in group.split())
        expected.add(f"formal/I{stage}-axioms.txt")
        if stage > 2:
            expected.update(f"checks/I{stage}-{name}" for name in ("controls.py", "checks.txt"))
    expected.add("checks/examples/checks.txt")
    expected.update("checks/examples/"+cmd[0] for cmd in EXAMPLES)
    seen = set()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ", 1)
        require(name in expected and name not in seen, "unexpected or duplicate: "+name)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest, name)
        seen.add(name)
    require(seen == expected, "incomplete manifest")
    print(f"Payload: {len(seen)} SHA-256 matches", flush=True)
    if packet:
        with zipfile.ZipFile(packet) as z:
            require(sorted(z.namelist()) == sorted(expected | {"SHA256SUMS"}), "ZIP inventory")
            for name in z.namelist():
                require(z.read(name) == (ROOT/name).read_bytes(), "ZIP bytes: "+name)
            print("ZIP: exact inventory and content match", flush=True)


def arithmetic(examples=True):
    for i in (3, 4, 5):
        out = run(sys.executable, "-B", f"I{i}-controls.py", cwd=CHECKS)
        require(out == (CHECKS/f"I{i}-checks.txt").read_text(encoding="utf-8").strip(),
                f"I{i} control transcript:\n"+out)
        print(f"I{i}: arithmetic PASS", flush=True)
    if not examples:
        print("Optional FLINT checks not run", flush=True)
        return
    outputs = []
    for cmd in EXAMPLES:
        print("Example:", cmd[0], flush=True)
        outputs.append(run(sys.executable, "-B", *cmd, cwd=CHECKS/"examples"))
    require("\n".join(outputs) == (CHECKS/"examples/checks.txt").read_text(encoding="utf-8").strip(),
            "FLINT transcript:\n"+"\n".join(outputs))
    print("FLINT: all four examples PASS", flush=True)


def audit(stage, count, out):
    log = (FORMAL/f"I{stage}-axioms.txt").read_text(encoding="utf-8").strip()
    require(out == log, f"I{stage} transcript:\n"+out)
    names = set()
    for line in out.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        require(m is not None, "unrecognised report: "+line)
        name, deps = m.groups()
        require(name.startswith(f"InverseI{stage}.") and name not in names, "unexpected: "+name)
        names.add(name)
        require({s.strip() for s in (deps or "").split(",") if s.strip()} <=
                {"propext", "Classical.choice", "Quot.sound"}, "unexpected dependency: "+name)
    require(len(names) == count, f"I{stage} report count")
    print(f"I{stage}: {count} reports match; standard axioms only", flush=True)


def build(binary, packages):
    binary, packages = binary.resolve(), packages.resolve()
    require(run("git", "-C", packages/"mathlib", "rev-parse", "HEAD") == LIB, "Mathlib revision")
    version = run(binary, "--version")
    require(LEAN in version and "4.34.0-rc2" in version, "Lean version or commit")
    libs = [d/".lake/build/lib/lean" for d in sorted(packages.iterdir())]
    with tempfile.TemporaryDirectory(prefix="CJ-P9-lean-") as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join([tmp]+[str(p) for p in libs if p.is_dir()]))
        work = Path(tmp)
        for stage, count, group in STAGES:
            modules = group.split()
            for name in modules:
                src = name+".lean"
                data = (FORMAL/src).read_bytes()
                require(not re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", data), src)
                (work/src).write_bytes(data)
                print("Lean:", name, flush=True)
                out = run(binary, "-j1", "-o", name+".olean", src, cwd=work, env=env)
                if name == modules[-1]:
                    audit(stage, count, out)
                else:
                    require(not out, name+": "+out)
    print("Lean: 28 modules, 260 reports PASS", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", type=Path, help="also compare every ZIP entry")
    p.add_argument("--lean", type=Path)
    p.add_argument("--packages", type=Path)
    p.add_argument("--skip-flint", action="store_true", help="skip only the FLINT examples")
    p.add_argument("--checks-only", action="store_true", help="no Lean build")
    args = p.parse_args()
    if not args.checks_only and not (args.lean and args.packages):
        p.error("specify --lean and --packages, or use --checks-only")
    inventory(args.packet)
    arithmetic(not args.skip_flint)
    if args.checks_only:
        print("Checks only: Lean not run")
    else:
        build(args.lean, args.packages)


if __name__ == "__main__":
    main()
