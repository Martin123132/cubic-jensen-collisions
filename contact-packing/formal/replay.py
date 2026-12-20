"""Rebuild the dependency closure of Contact Packing A in an isolated Lean path."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

ROOT = Path(__file__).resolve().parent
PARENT = "b177b8b43657bb8a67c7c57a5d9efe32f23f7bd6cae41e9fdd0be6285d8e4f5b"
PUBLIC = "25e7b3e8a3f055628decea5b2fe468a49191d49ba52c66122628ea725a177d24"
MATHLIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
LEAN = "6a10ac8c22beadecabdbb0919c2b50214762f91d"
LIBS = "mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible".split()
OWN = set("PackBase PackFamily PackBoundary PackSecond PackDegree PackZero PackBound "
          "PackFive PackException PackCount TheoremA".split())
REPORTS = set("packing exact_multiplicity gcd_count bridge double fifth second_count "
              "only53 two53 full_iff theoremA complex_A".split())
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def a8_modules(folder):
    manifest = folder / "SHA256SUMS"
    pin = sha(manifest)
    need(pin in (PARENT, PUBLIC), "Not the pinned A8/RC2 manifest")
    entries = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, rel = line.split("  ", 1)
        if rel.endswith(".lean"):
            path = folder / rel
            need(sha(path) == digest, f"A8 source mismatch: {rel}")
            entries[path.stem] = path
    need(len(entries) == 75 and not (entries.keys() & OWN), "A8 inventory mismatch")
    return entries


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--a8", required=True, type=Path, help="Frozen A8 or RC2 appell-powers directory")
    parser.add_argument("--packages", required=True, type=Path, help="Prebuilt Mathlib package parent")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--workers", type=int, choices=(1, 2), default=1)
    parser.add_argument("--record", action="store_true", help="Create a new reference; never overwrite it")
    args = parser.parse_args()
    packages = args.packages.resolve(strict=True)
    lean = shutil.which(args.lean)
    need(lean, "Lean executable not found")
    libs = [(packages / p / ".lake/build/lib/lean").resolve(strict=True) for p in LIBS]
    paths = a8_modules(args.a8.resolve(strict=True))
    paths.update({name: ROOT / (name + ".lean") for name in OWN})
    deps, digests = {}, {}

    def add(name):
        if name in deps:
            return
        path = paths[name]
        data = path.read_text(encoding="utf-8")
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", data), name)
        imports = re.findall(r"^import\s+(\S+)", data, re.M)
        parents = {x for x in imports if not x.startswith("Mathlib.")}
        need(parents <= paths.keys(), "Unexpected import in " + name)
        for p in sorted(parents):
            add(p)
        digests[name] = sha(path)
        deps[name] = parents

    add("TheoremA")
    need(len(deps) == 42 and OWN <= deps.keys(), "Unexpected proof closure")
    ref = ROOT / "replay.txt"
    if args.record:
        need(not ref.exists(), "Reference exists")
    flags = 0
    if os.name == "nt":
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
    elif hasattr(os, "nice"):
        os.nice(5)
    sys.stdout.reconfigure(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="pack-lean-") as td:
        tmp = Path(td)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [tmp, *libs])))

        def run(command, seconds):
            p = subprocess.run(command, cwd=tmp, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=seconds, encoding="utf-8",
                               creationflags=flags)
            need(p.returncode == 0, f"{command[-1]} failed:\n{p.stdout}")
            return p.stdout.strip()

        version = run([lean, "--version"], 30)
        need("4.34.0-rc2" in version and LEAN in version, version)
        rev = run(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], 30)
        need(rev == MATHLIB, "Mathlib revision mismatch")
        print("Pinned compiler and Mathlib; 75 A8 hashes verified. Rebuilding 31 A8 + 11 packing sources.", flush=True)
        for name in deps:
            dest = tmp / (name + ".lean")
            shutil.copyfile(paths[name], dest)
            need(sha(dest) == digests[name], "Source changed during copy")

        def compile_one(name):
            out = run([lean, "-j1", "-M", "5000", "-T", "2500000",
                       "-o", name+".olean", name+".lean"], 480)
            need(not re.search(r"warning:|error:|sorryAx", out), name + ": " + out)
            for line in out.splitlines():
                if "depends on axioms:" in line:
                    need(line.endswith(AXIOMS), line)
            return out

        done, active = {}, {}
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            while len(done) < len(deps):
                for name in deps:
                    if len(active) == args.workers:
                        break
                    if name not in done and name not in active.values() and deps[name] <= done.keys():
                        active[pool.submit(compile_one, name)] = name
                need(active, "Dependency cycle")
                for job in wait(active, return_when=FIRST_COMPLETED).done:
                    name = active.pop(job)
                    done[name] = job.result()
                    print(f"{len(done):02}/{len(deps)} {name}", flush=True)

        lines = [f"Lean 4.34.0-rc2 {LEAN}", f"Mathlib {MATHLIB}"]
        for name in deps:
            lines.append(f"{name}.lean {digests[name]}")
            if done[name]:
                lines.append(done[name])
            need(sha(paths[name]) == digests[name], "Source changed: " + name)
        all_reports = "\n".join(lines)
        for name in REPORTS:
            need(f"'Packing.{name}' depends on axioms: {AXIOMS}" in all_reports.splitlines(), name)
        count = all_reports.count("depends on axioms:")
        summary = f"PASS 42 files, {count} reports including 12 packing reports."
        transcript = all_reports + "\n" + summary + "\n"
        if args.record:
            with ref.open("x", encoding="utf-8", newline="\n") as log:
                log.write(transcript)
        else:
            need(ref.read_text(encoding="utf-8") == transcript, "Transcript mismatch")
        print(summary)


if __name__ == "__main__":
    main()
