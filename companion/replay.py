"""Sequential replay. The proof requires finite.py and continuum.py, not log equality."""
from pathlib import Path
import platform
import subprocess
import sys
import flint
import gmpy2

root = Path(__file__).resolve().parent
print("Python",platform.python_version(),"gmpy2",gmpy2.version(),"python-flint",flint.__version__)
for program,expected in (("witness","brackets.csv"),("finite","finite.txt"),
                         ("continuum","continuum.txt"),("crosscheck","crosscheck.txt")):
    p = subprocess.run([sys.executable,"-B",program+".py"],timeout=270,
                       cwd=root, capture_output=True, text=True, check=False)
    if p.returncode or p.stderr:
        raise RuntimeError((program,p.returncode,p.stdout[-300:],p.stderr[-800:]))
    if p.stdout != (root/expected).read_text(encoding="ascii"):
        raise ArithmeticError((program,"transcript mismatch; inspect versions and results"))
    print(program, "exit 0, empty stderr, exact text match after newline normalization",flush=True)
print("PASS")
