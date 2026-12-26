"""Paper thirteen, RC1. Run offline from a fresh extraction."""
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


LIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
LEAN = "6a10ac8c22beadecabdbb0919c2b50214762f91d"

TREES = {
    "inverse": "ActualRecord AllPairs Assemble Bottleneck Branch Calibration Cases Census Certificates Charts Classification Clocks Closure CoefficientBall CompactPairs Contact CouplingScale Differentials Dilation Directions DiscMatch Discs Endpoint Exceptional Family FamilyLaw Fifteen FinalRows FiveFactors FiveReal FixedSlice FixedTimes FreeCircle FullTiming Heat HeatWeight Implicit Initial Inner InverseAudit InverseSharp JointRadius Kernel Labels Lists Loss Lower Match MatchingLaw MeanShift NonEven Normalize Observations Oriented Outer Pairing Parity Persistence Pivots Points PowerLaw Prefix Profiles Project Punctured PureRow Radius RankSix RealShift RecordBound Reflection Remainders Restrictions RootPath Rows SecantLaw Secants Seventh Sextic SignedAudit SliceAudit SliceCosts Slopes SourcePair Spatial SpecialRows SwitchRows Switches Symmetric Tally Tangent Three ThreeDiscLaw TimeRecord TimeScale Variation WeightedLaw".split(),
    "forward": "ActualTime Approximate Assemble Bottleneck Boundary Classes ClockShift Columns Comparison Contact ContactBall CoprimeRows DiscMatch Discs Drop EveryDegree Family Fifteen ForwardAudit ForwardLaw FreeCircle Heat Inner JetPrice JetSmooth Labels Lists LocalBound Loss MatchingLaw MovingPath NearTime NearbyAudit Outer PairChoice Pivot Pivots Points Prices Profile Profiles RealShift RealSix Remainders RootCharts RootPath Rows SecantLaw Sextic SexticHeat SharpAudit SharpModel SixBridge SixTimes Sources Spectra Spectrum Tally TimePolynomial TopTime Translate Transport Trap Uniform".split(),
}
GROUPS = {
    "SignedAudit": ("R2", "inverse", 176, "SourcePair SpecialRows SecantLaw Profiles Outer Inner Clocks Fifteen Tally ActualRecord FiveReal Spatial Seventh FamilyLaw".split()),
    "SliceAudit": ("R3", "inverse", 62, "HeatWeight CouplingScale FixedSlice SliceCosts Restrictions Calibration FixedTimes PowerLaw InverseSharp".split()),
    "InverseAudit": ("R4", "inverse", 69, "RootPath FreeCircle DiscMatch MatchingLaw CoefficientBall FiveFactors Oriented JointRadius Normalize Endpoint AllPairs".split()),
    "NearbyAudit": ("R5", "forward", 64, "Pivot Columns Trap Profile Boundary Drop Uniform Heat Contact Translate Approximate Transport".split()),
    "ForwardAudit": ("R6", "forward", 91, "Sources TimePolynomial JetSmooth ContactBall Spectra TopTime JetPrice NearTime MovingPath PairChoice ActualTime ForwardLaw".split()),
    "SharpAudit": ("R7", "forward", 74, "SharpModel RootCharts Labels LocalBound ClockShift Prices CoprimeRows SixBridge SixTimes RealSix Comparison Family EveryDegree Classes Spectrum".split()),
}
FORMAL = ROOT / "formal"
CHECKS = [("R1", n+".py", n+".txt") for n in ("check", "integer", "stress")]
CHECKS += [(f"R{i}", "controls.py", "checks.txt") for i in range(2,8)]


def source(side, n):
    return FORMAL / side / (n + ".lean")


DECL = r"^(?:@\[fun_prop\] )?(?:theorem|lemma|def|abbrev|structure)\s+([^\s:({]+)"
AX = r"'((?:Positions|Slice|Inverse|Nearby|Forward|Sharp)\.[^\s']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"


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
    stage, side, count, modules = GROUPS[key]
    names = []
    for name in modules:
        s = source(side, name).read_text(encoding="utf-8")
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
    expected = {source(s,n).relative_to(ROOT).as_posix() for s in TREES for n in TREES[s]}
    expected.update(["README.md","PROVENANCE.md","formal/LICENSE","verify.py",
                     "paper-thirteen.pdf","paper-thirteen.tex"])
    expected.update("formal/"+s+"-axioms.txt" for s,_,_,_ in GROUPS.values())
    expected.update("checks/"+s+"/"+n for s,py,txt in CHECKS for n in (py,txt))
    return expected


def checks():
    for side, modules in TREES.items():
        for n in modules:
            s = source(side,n).read_text(encoding="utf-8")
            require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", s), n)
    for key,(stage,_,_,_) in GROUPS.items():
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
    # Names in the two source trees intentionally overlap. Never reuse objects.
    for side in TREES:
        replay(side, lean, libs, o.jobs)
    print("Both clean builds and all six live audits PASS", flush=True)


def replay(side, lean, libs, jobs):
    with tempfile.TemporaryDirectory(prefix="CJ13-") as tmp:
        work = Path(tmp)
        chain = [tmp]
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(chain+[str(p) for p in libs if p.is_dir()]))
        order = TREES[side]
        for n in order:
            (work/(n+".lean")).write_bytes(source(side,n).read_bytes())
        deps = {n:set(re.findall(r"^import (\w+)",(work/(n+".lean")).read_text(encoding="utf-8"),re.M))
                & set(order) for n in order}

        def one(n):
            log = run(lean, "-j1", "-s65536", "-o", n+".olean", n+".lean", env=env, cwd=work)
            if n in GROUPS:
                audit(n, log)
            else:
                require(not log,n+": "+log)

        done = set()
        pending = list(order)
        running = {}
        with ThreadPoolExecutor(jobs) as pool:
            while pending or running:
                for n in list(pending):
                    if len(running) == jobs:
                        break
                    if deps[n] <= done:
                        pending.remove(n)
                        running[pool.submit(one,n)] = n
                require(running,"cyclic import")
                for f in wait(running, return_when=FIRST_COMPLETED).done:
                    n = running.pop(f)
                    f.result()
                    done.add(n)
                    print(f"{side} {len(done)}/{len(order)} PASS: {n}",flush=True)
        print(f"Clean {side} replay PASS", flush=True)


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
