"""Check the archived inputs, then reproduce each result without rewriting it."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CHECKS = {
    "check_order.py": "order_checks.json",
    "check_edge_margin.py": "edge_margin.json",
    "check_remainder.py": "remainder_checks.json",
    "verify_cubic.py": "checks.json",
    "cosine_test.py": "cosine.json",
}


def check_integrity():
    entries = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    expected = {p.relative_to(ROOT).as_posix()
                for folder in ("paper", "verification", "results", "provenance")
                for p in (ROOT / folder).iterdir() if p.is_file()}
    for line in entries:
        digest, name = line.split("  ", 1)
        if name not in expected:
            raise SystemExit(f"Unexpected or repeated checksum entry: {name}")
        expected.remove(name)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {name}")
    if expected:
        raise SystemExit(f"Files missing from SHA256SUMS: {sorted(expected)}")
    print(f"Verified {len(entries)} archived files.", flush=True)


def replay(script, record, work):
    args = [sys.executable, "-I", "-B", script]
    shutil.copyfile(ROOT / "verification" / script, work / script)
    saved = ROOT / "results" / record
    # The original order checker expects its reference beside the script and
    # compares bytes itself. The other four emit JSON on standard output.
    if script == "check_order.py":
        shutil.copyfile(saved, work / record)
    result = subprocess.run(args, cwd=work, stdout=subprocess.PIPE, check=True, timeout=180)
    if script == "check_order.py":
        print(result.stdout.decode("ascii").strip())
    elif json.loads(result.stdout) != json.loads(saved.read_bytes()):
        raise SystemExit(f"{script}: calculated result differs from {record}")
    print(f"PASS  {script} -> {record}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization; the checks require assertions.")
    check_integrity()
    with TemporaryDirectory(prefix="jensen-replay-") as tmp:
        for script, record in CHECKS.items():
            replay(script, record, Path(tmp))
    print(f"All {len(CHECKS)} checks reproduced.")
