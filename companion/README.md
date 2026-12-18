# Sharp curvature bounds for first collisions in a cubic Appell family

**Martin Ollett** | Companion paper, research draft 1.1 | 18 December 2026

[Read the paper](convexity.pdf) | [TeX source](convexity.tex) | [Referee brief](REFEREE.md) | [Checksums](SHA256SUMS)

Mathematical and computational contributions by OpenAI Codex. Page 15 explains the roles of the author, Codex, ChatGPT and Dot. The draft is for independent review. It has not been formally verified or independently peer reviewed by a human.

## Result

For $P_n(y,q)=n![u^n]\exp(yu+qu^2+u^3/12)$, start at large negative $q$ and increase $q$ to the first real-root collision $q_n$. Set $a_n=(-8q_n/3)^3$ and $B_n=n^{3/2}(a_{n+1}-2a_n+a_{n-1})$.

- **Theorem 1 (p. 1).** For all integer $n\ge4$, $B_4\le B_n\le B_{13}$. Each endpoint is attained just once. These are exact finite-degree constants; $B_4$ is between 2.895322 and 2.895323 and $B_{13}$ between 3.375641 and 3.375642.
- **Corollary 2 (p. 2).** For a sequence starting at $r\ge3$, the supremum shift for strict decrease of $\sqrt{(n-d)/n}\,\lambda_n$ is $r-a_r/(a_{r+1}-a_r)$. At the boundary the first two terms tie and all later comparisons are strict. In particular, the shift for $r=3$ is $(22-2\sqrt2)/7$.
- **Appendix A (p. 13).** A different Appell generator with the same cubic term after rescaling has the same ordering of the colliding pair in degrees 3, 4 and 5 but negative curvature there. Ordering alone is insufficient.

This concerns an exact polynomial family, not a zeta-zero conjecture. The [earlier Jensen paper, Revision 3](https://github.com/Martin123132/cubic-jensen-collisions/tree/be10fdcb4ad79995dad96b933342e71a06799284) supplies context only. Neither that repository nor any other local project is needed to read, build or check this draft.

## Reproduce the proof checks

Extract all files together, keeping their names. Use a fresh Python environment. The reference environment was 64-bit CPython 3.13.13 with gmpy2 2.3.1 and python-flint 0.9.0. On Windows PowerShell:

```powershell
py -3.13 -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
.\.venv\Scripts\python.exe -B finite.py
.\.venv\Scripts\python.exe -B continuum.py
```

On a POSIX shell:

```sh
python3.13 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B finite.py
python -B continuum.py
```

After dependencies are installed the checkers run offline. The two required calculations are:

1. `finite.py` uses integers and rational numbers to check the signs in `brackets.csv`, the finite comparisons and the anchor at 1,024. Expect `PASS`. The 1,023 proposed contacts cover degrees 3 through 1,025, giving centers 4 through 1,024.
2. `continuum.py` imports `errors.py` and encloses the whole interpolation range using Arb. Expect `PASS 512` with no arguments. Section 5 supplies the first-contact induction; Section 6 converts the derivative bound into discrete bounds for all centers from 1,025 onward.

The analytic arguments in the paper are necessary in addition to successful program runs. A timeout or an exception is not a pass. The reference finite and continuum programs have internal time limits of 180 and 220 seconds respectively.

## Further checks and rebuild

Use the environment's Python for the following commands. On Windows substitute `.\.venv\Scripts\python.exe` for `python`.

- `python -B replay.py` sequentially runs `witness.py`, `finite.py`, `continuum.py` and `crosscheck.py`. It compares standard output to `brackets.csv`, `finite.txt`, `continuum.txt` and `crosscheck.txt` respectively after normalizing line endings. Any nonzero exit or standard error fails the replay. `replay.txt` records the reference run. Differences in library versions can affect output formatting; inspect any mismatch rather than replacing the references.
- `python -B figure.py --check` checks the saved vector plot and four rounded values from the rational enclosures. Floating point only places the marks. The plot is not a proof step.
- Optional: `python -m pip install sympy==1.14.0` then `python -B compare.py` checks the algebra in Appendix A, the shift identities and additional low-degree normalizations. Compare to `checks.txt`. SymPy is not a dependency of the main proof checkers.
- To rebuild in a working copy, run `tectonic convexity.tex` with `curvature-plot.tex` in the same folder. Once the required TeX resources are cached, use `tectonic --only-cached convexity.tex`. PDF byte equality across TeX installations is not required.

## Integrity and provenance

Draft 1.1 makes the three initial quartic root counts explicit in Appendix A (p. 13). No result, verifier or input data changed from draft 1.

Verify the distributed files **before** rebuilding. On systems with GNU coreutils use `sha256sum -c SHA256SUMS`. PowerShell equivalent:

```powershell
foreach ($line in Get-Content -LiteralPath SHA256SUMS) {
    $digest, $file = $line -split '  ', 2
    if ((Get-FileHash -LiteralPath $file -Algorithm SHA256 -ErrorAction Stop).Hash -ne $digest) {
        throw "Checksum mismatch: $file"
    }
}
```

The manifest covers every distributed file other than itself. It checks integrity, not mathematical correctness. Two earlier research packages supplied files without modification:

- `2026-12-18-discrete-convexity`: the 12 proof, witness, replay, requirements and reference data files. SHA-256 of its manifest: `229e015de6ca43b937151993a0e78095fdf3c0d77cb67ce8bc7dc7306bed531c`.
- `2026-12-18-convexity-prior-art`: `compare.py` and `checks.txt`. SHA-256 of its manifest: `e689c5fce64e9b3078931be7a9651d0c6d93453c463ce4b9503745e6ef3068f5`.

The companion manuscript, plot and reader materials are separate from both inputs. No claim of first publication or historical priority is made.
