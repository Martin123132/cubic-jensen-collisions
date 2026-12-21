"""Offline rebuild of the cubic trace theorems. Only the prebuilt Lean and Mathlib dependencies are reused."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
MODULES = """Rigidity Powers Layer Digit Slope Transfer Early Lift Symmetry Middle Orders Obstruction Matching Isomorphism Precision Classes Change Integers Bridge FieldLaw Compact Roots Fields Truncation Cutoff Complete Exponent Raise Ratio Periods Transport Tests IntegralWeights Compatible Pointwise Uniform Closed Defect Audit""".split()
VERSION = "4.34.0-rc2"
LEAN_COMMIT = "6a10ac8c22beadecabdbb0919c2b50214762f91d"
MATHLIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
LIBS = "mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(cmd, cwd, env, deadline):
    remaining = int(deadline - time.monotonic())
    require(remaining > 0, "Replay deadline exceeded")
    flags = 0
    if os.name == "nt":
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
    proc = subprocess.run(cmd, cwd=cwd, env=env, creationflags=flags,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=min(remaining, 240), text=True, encoding="utf-8")
    require(proc.returncode == 0, proc.stdout or f"Exit code {proc.returncode}")
    return proc.stdout.strip()


def audit(log, names):
    lines = log.splitlines()
    require(len(names) == len(set(names)) == len(lines) == 219, "Wrong report count")
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        m = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]+)\]", line)
        require(m and set(m[1].split(", ")) <= ALLOWED, "Unexpected report: " + line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Pinned lean executable")
    parser.add_argument("--packages", required=True, type=Path, help="Prebuilt .lake/packages")
    opt = parser.parse_args()
    ref = ROOT / "replay.txt"
    lean = shutil.which(opt.lean)
    require(lean, "Lean not found")
    packs = opt.packages.resolve()
    deps = [packs / x / ".lake/build/lib/lean" for x in LIBS]
    require(all(x.is_dir() for x in deps), "Missing dependency build directory")
    deadline = time.monotonic() + 2100
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="cubic-trace-") as path:
        work = Path(path)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [work, *deps]))
        version = run([lean, "--version"], work, env, deadline)
        require("version " + VERSION + "," in version and LEAN_COMMIT in version, version)
        revision = run(["git", "-C", str(packs / "mathlib"), "rev-parse", "HEAD"],
                       work, env, deadline)
        require(revision == MATHLIB, "Wrong Mathlib revision")
        report = [f"Lean {VERSION} {LEAN_COMMIT}", "Mathlib HEAD " + revision]
        declarations = []
        for i, module in enumerate(MODULES, 1):
            filename = module + ".lean"
            src = (ROOT / filename).read_bytes()
            code = src.decode("utf-8")
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",
                                  code), "Rejected token in " + filename)
            (work / filename).write_bytes(src)
            print(f"{i:02d}/{len(MODULES)} {module}", flush=True)
            cmd = [lean, "-j1", "-M", "4800", "-T", "2500000", "-o", module + ".olean", filename]
            out = run(cmd, work, env, deadline)
            report.append(hashlib.sha256(src).hexdigest() + "  " + filename)
            if module != "Audit":
                require(not out, out)
                scope = []
                for row in code.splitlines():
                    if row.startswith("namespace "):
                        scope.append(row.split()[1])
                    elif row.startswith("end "):
                        scope.pop()
                    elif row.startswith(("lemma ", "theorem ")):
                        declarations.append(".".join(scope + [row.split()[1]]))
            else:
                names = re.findall(r"^#print axioms (\S+)$", code, re.M)
                require(names == declarations, "Audit list and source declarations differ")
                audit(out, names)
                report.append(out)
        report.append(f"PASS: {len(MODULES)} modules; {len(declarations)} axiom reports.")
    text = "\n".join(report) + "\n"
    require(ref.read_text(encoding="utf-8") == text, "Transcript mismatch")
    print(report[-1])


if __name__ == "__main__":
    main()
