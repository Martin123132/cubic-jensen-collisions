"""Paper twelve, RC2. Run offline from a fresh extraction."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

ROOT = Path(__file__).resolve().parent


DEPS = "Sextic Rows Remainders Assemble Pivots Points Heat Prefix Secants RankSix Certificates SwitchRows Switches Cases Classification Match Exceptional RealShift".split()
LIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
LEAN = "6a10ac8c22beadecabdbb0919c2b50214762f91d"

GROUPS = {
    "TimingAudit": ("T2", 201, "Loss Census Slopes Discs Pairing Lists Bottleneck Persistence Variation TimeRecord Three Reflection Family Directions Parity Contact Closure Implicit Lower Branch Differentials Labels Charts ThreeDiscLaw".split()),
    "RankAudit": ("T3", 89, "Tangent Observations Initial FinalRows Kernel PureRow NonEven Project Symmetric RecordBound Punctured".split()),
    "GlobalAudit": ("T4", 63, "Dilation TimeScale Radius CompactPairs WeightedLaw Collapse MeanShift FullTiming".split()),
    "SharpAudit": ("T5", 42, "FifthRecord RadialTiming RealArc Prescribed SharpLaw".split()),
}
SOURCES = [n for a,(_,_,ns) in GROUPS.items() for n in ns+[a]]
FORMAL = ROOT / "formal"
CHECKS = [("T1", "check.py", "checks.txt"), ("T1", "newton.py", "newton.txt")]
CHECKS += [(f"T{i}", "controls.py", "checks.txt") for i in range(2,6)]


def source(n):
    return (FORMAL / "deps" if n in DEPS else FORMAL) / (n + ".lean")


DECL = r"^(?:@\[fun_prop\] )?(?:theorem|lemma|def|abbrev|structure)\s+([^\s:({]+)"
AX = r"'(Timing\.[^\s']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"


def require(ok, what):
    if not ok:
        raise SystemExit("FAIL: " + what)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def run(*cmd, cwd=ROOT, env=None):
    r = subprocess.run(cmd, cwd=cwd, env=env, timeout=960, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       creationflags=getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0))
    require(not r.returncode, r.stdout or str(cmd))
    return r.stdout.strip()


def audit(key, out):
    stage, count, modules = GROUPS[key]
    names = []
    for name in modules:
        s = source(name).read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", s), name)
        ns = []
        for line in s.splitlines():
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            if line.startswith("end "):
                require(ns.pop() == line.split()[1], "namespace: "+name)
            m = re.match(DECL, line)
            if m:
                names.append(".".join(ns+[m[1]]))
        require(not ns, "unclosed namespace")
    require(len(names) == len(set(names)) == count, "declaration inventory")
    reports = re.findall(AX, out)
    require([n for n,_ in reports] == names, "axiom coverage or order")
    for n,deps in reports:
        require({x.strip() for x in deps.split(",") if x.strip()} <=
                {"propext","Classical.choice","Quot.sound"}, "axioms: "+n)
    require(out == (FORMAL/(stage+"-axioms.txt")).read_text(encoding="utf-8").strip(), "transcript")
    print(f"{len(names)} {stage} reports, standard axioms only: PASS", flush=True)


def inventory():
    expected = {source(s).relative_to(ROOT).as_posix() for s in DEPS + SOURCES}
    expected.update(["README.md","PROVENANCE.md","formal/deps/LICENSE","verify.py",
                     "paper-twelve.pdf","paper-twelve.tex"])
    expected.update("formal/"+s+"-axioms.txt" for s,_,_ in GROUPS.values())
    expected.update("checks/"+s+"/"+n for s,py,txt in CHECKS for n in (py,txt))
    return expected


def checks():
    for name in DEPS + SOURCES:
        s = source(name).read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", s), name)
    for key,(stage,_,_) in GROUPS.items():
        audit(key, (FORMAL/(stage+"-axioms.txt")).read_text(encoding="utf-8").strip())
    for stage,py,txt in CHECKS:
        folder = ROOT/"checks"/stage
        require(run(sys.executable, "-B", py, cwd=folder) ==
                (folder/txt).read_text(encoding="utf-8").strip(), "output: "+stage+"/"+py)
        print(f"{stage}/{py} PASS", flush=True)


def files(o):
    expected = inventory()
    missing = expected.copy()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="ascii").splitlines():
        sha, name = line.split("  ",1)
        require(name in missing, "duplicate or unexpected manifest path " + name)
        missing.remove(name)
        require(digest((ROOT/name).read_bytes()) == sha, name)
    require(not missing, "incomplete manifest")
    print(f"{len(expected)} payload hashes PASS", flush=True)
    if o.packet:
        with zipfile.ZipFile(o.packet) as z:
            require(sorted(z.namelist()) == sorted(expected | {"SHA256SUMS"}), "archive names")
            for name in z.namelist():
                require(z.read(name) == (ROOT/name).read_bytes(), "archive: "+name)
            print(f"{len(z.namelist())} archive entries PASS", flush=True)
    checks()


def build(o):
    require(o.lean and o.packages, "need --lean --packages")
    packages,lean = o.packages.resolve(),o.lean.resolve()
    require(run("git","-C",packages/"mathlib","rev-parse","HEAD")==LIB,"Mathlib revision")
    v = run(lean,"--version")
    require(LEAN in v and "4.34.0-rc2" in v, "Lean version or commit")
    libs = [d/".lake/build/lib/lean" for d in sorted(packages.iterdir())]
    with tempfile.TemporaryDirectory(prefix="CJ-paper12-") as tmp:
        work = Path(tmp)
        chain = [tmp]
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(chain+[str(p) for p in libs if p.is_dir()]))
        order = list(DEPS) + SOURCES
        for n in order:
            (work/(n+".lean")).write_bytes(source(n).read_bytes())
        deps = {n:set(re.findall(r"^import (\w+)",(work/(n+".lean")).read_text(encoding="utf-8"),re.M))
                & set(order) for n in order}

        def one(n):
            log = run(lean, "-j1", "-M5600", "-o", n+".olean", n+".lean", env=env, cwd=work)
            if n in GROUPS:
                audit(n, log)
            else:
                require(not log,n+": "+log)

        done = set()
        pending = list(order)
        running = {}
        with ThreadPoolExecutor(o.jobs) as pool:
            while pending or running:
                for n in list(pending):
                    if len(running) == o.jobs:
                        break
                    if deps[n] <= done:
                        pending.remove(n)
                        running[pool.submit(one,n)] = n
                require(running,"cyclic import")
                for f in wait(running, return_when=FIRST_COMPLETED).done:
                    n = running.pop(f)
                    f.result()
                    done.add(n)
                    print(f"{len(done)}/{len(order)} PASS: {n}",flush=True)
        print("Clean paper twelve Lean replay PASS",flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for n in ("packages","packet","lean"):
        ap.add_argument("--"+n, type=Path)
    ap.add_argument("--jobs", type=int, choices=[1,2], default=1)
    ap.add_argument("--files-only", action="store_true",
                    help="verify archive, stored report and arithmetic, without running Lean")
    o = ap.parse_args()
    files(o)
    if not o.files_only:
        build(o)


if __name__ == "__main__":
    main()
