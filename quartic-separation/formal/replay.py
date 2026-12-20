"""Rebuild the quartic-separation proof from source with a prebuilt Mathlib."""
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
MATHLIB = "85e3a25e006c35636f0e53b0e9296caca2685bc0"
LEAN = "6a10ac8c22beadecabdbb0919c2b50214762f91d"
LIBS = "mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible".split()
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--packages", required=True, type=Path, help="Prebuilt Mathlib package parent")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--workers", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    packages = args.packages.resolve(strict=True)
    lean = shutil.which(args.lean)
    need(lean, "Lean executable not found")
    libs = [(packages / p / ".lake/build/lib/lean").resolve(strict=True) for p in LIBS]

    paths = {p.stem: p for p in ROOT.glob("*.lean")}
    ref = (ROOT / "replay.txt").read_text(encoding="utf-8")
    expected = dict(re.findall(r"^(\w+)\.lean ([0-9a-f]{64})$", ref, re.M))
    need(set(expected) == set(paths) and len(paths) == 88, "Source inventory mismatch")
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


    add("Triple")
    add("LeadingMoving")
    need(digests == expected, "Proof closure or source hashes differ")
    flags = 0
    if os.name == "nt":
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
    elif hasattr(os, "nice"):
        os.nice(5)
    sys.stdout.reconfigure(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="quartic-lean-") as td:
        tmp = Path(td)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [tmp, *libs])))

        def run(command, seconds):
            p = subprocess.run(command, cwd=tmp, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=seconds, encoding="utf-8",
                               creationflags=flags)
            need(p.returncode == 0, f"{command[-1]} failed:\n{p.stdout}")
            return p.stdout.strip()

        version = run([lean, "--version"], 30)
        match = re.fullmatch(r"Lean \(version ([^, ]+), (?:[\w.+-]+, )?commit ([0-9a-f]{40})(?:, [\w.+-]+)?\)", version)
        need(match and match.groups() == ("4.34.0-rc2", LEAN), version)
        rev = run(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], 30)
        need(rev == MATHLIB, "Mathlib revision mismatch")
        print("Compiler, Mathlib revision and all source hashes verified.", flush=True)
        for name in deps:
            dest = tmp / (name + ".lean")
            shutil.copyfile(paths[name], dest)
            need(sha(dest) == digests[name], "Source changed during copy")

        def compile_one(name):
            out = run([lean, "-j1", "-M", "4800", "-T", "2500000",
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
        for name in expected:
            lines.append(f"{name}.lean {digests[name]}")
            if done[name]:
                lines.append(done[name])
            need(sha(paths[name]) == digests[name], "Source changed: " + name)
        all_reports = "\n".join(lines)
        count = all_reports.count("depends on axioms:")
        need(count == 216, f"Expected 216 axiom reports, found {count}")
        summary = f"PASS 88 Lean sources, {count} axiom reports."
        need(ref == all_reports + "\n" + summary + "\n", "Transcript mismatch")
        print(summary)


if __name__ == "__main__":
    main()
