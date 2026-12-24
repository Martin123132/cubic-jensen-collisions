"""Offline checks for paper ten. The original research archives are not required."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def require(value, message):
    if not value:
        raise SystemExit("FAIL: " + message)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--files-only", action="store_true")
    cli.add_argument("--packet", type=Path)
    cli.add_argument("--lean", type=Path)
    cli.add_argument("--packages", type=Path)
    args = cli.parse_args()
    if not args.files_only:
        require(args.lean and args.packages, "supply --lean and --packages or use --files-only")

    required = {"paper-ten.tex", "paper-ten.pdf", "README.md", "PROVENANCE.md", "verify.py",
                "checks/checks.txt", "checks/verify.py", "checks/identities.txt",
                "formal/SHA256SUMS"}
    for row in (ROOT / "formal" / "SHA256SUMS").read_text("ascii").splitlines():
        name = row.split("  ", 1)[1]
        require(Path(name).name == name and name not in ("", ".", ".."), "nested path")
        required.add("formal/" + name)
    require(len(required) == 36, "inventory count")
    missing = required.copy()
    for row in (ROOT / "SHA256SUMS").read_text("ascii").splitlines():
        sha, name = row.split("  ", 1)
        require(name in missing, "unexpected or duplicate entry: " + name)
        missing.remove(name)
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == sha, name)
    require(not missing, "missing entries: " + str(missing))
    if args.packet:
        with ZipFile(args.packet) as archive:
            require(sorted(archive.namelist()) == sorted(required | {"SHA256SUMS"}), "ZIP inventory")
            for name in archive.namelist():
                require(archive.read(name) == (ROOT / name).read_bytes(), "ZIP: " + name)
        print("37 archive entries PASS", flush=True)
    print("36 payload hashes PASS", flush=True)
    out = subprocess.run([sys.executable, "-B", "verify.py"], cwd=ROOT / "checks",
                         check=True, capture_output=True, encoding="utf-8", timeout=180)
    require(out.stdout.strip() == (ROOT / "checks" / "checks.txt").read_text("utf-8").strip(),
            "integer transcript")
    print("Hankel determinant and both elimination identities PASS", flush=True)
    flags = (["--files-only"] if args.files_only else
             ["--lean", str(args.lean.resolve()), "--packages", str(args.packages.resolve())])
    subprocess.run([sys.executable, "-B", "replay.py", *flags], cwd=ROOT / "formal", check=True)
    print("Paper ten: " + ("files and controls (no Lean compilation)" if args.files_only
                          else "full replay") + " PASS")


if __name__ == "__main__":
    main()
