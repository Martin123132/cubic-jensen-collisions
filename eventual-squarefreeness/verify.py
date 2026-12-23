"""Offline replay for paper seven RC1. Python 3.13, python-flint 0.9.0."""
import hashlib
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SUITES = ('blocks.py', 'local.py', 'transfer.py', 'budget.py')


def hashes():
    rows = (HERE / 'SHA256SUMS').read_text(encoding='ascii').splitlines()
    seen = set()
    for row in rows:
        expected, name = row.split('  ', 1)
        if name in seen or Path(name).name != name or name.startswith('.'):
            raise SystemExit('Invalid manifest entry: ' + name)
        data = (HERE / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit('Hash mismatch: ' + name + ' (verify original bytes, including newlines)')
        seen.add(name)
    required = {*SUITES, 'pencil.py', 'verify.py', 'checks.txt', 'paper-seven.pdf',
                'paper-seven.tex', 'README.md', 'PROVENANCE.md'}
    if seen != required:
        raise SystemExit('Unexpected manifest contents')
    print('RC1: %d payload hashes verified' % len(seen), flush=True)


def replay():
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    import flint
    print('Python %s; python-flint %s' % (sys.version.split()[0], flint.__version__), flush=True)
    expected = (HERE / 'checks.txt').read_text(encoding='utf-8').splitlines()
    cursor = 0
    for suite in SUITES:
        p = subprocess.run([sys.executable, '-B', suite], cwd=HERE, text=True, encoding='utf-8',
                           stdout=subprocess.PIPE, timeout=300, check=True)
        lines = p.stdout.splitlines()
        if not lines or lines != expected[cursor:cursor+len(lines)]:
            raise SystemExit('Transcript mismatch in ' + suite + ':\n' + p.stdout)
        cursor += len(lines)
        print('%s: %d lines matched' % (suite, len(lines)), flush=True)
    if cursor != len(expected):
        raise SystemExit('Incomplete transcript')
    print('All four exact controls matched. These are finite checks, not the asymptotic proof.')


if __name__ == '__main__':
    hashes()
    replay()
