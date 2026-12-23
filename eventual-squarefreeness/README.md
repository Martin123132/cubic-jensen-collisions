# Eventual squarefreeness of the cubic heat discriminant

**Martin Ollett | Paper seven | RC1 | 23 December 2026**

Public research draft for independent review. The [original RC1 archive](../archives/eventual-squarefreeness-RC1.zip) preserves the review copy. This edition updates the draft labels and corresponding hashes; the mathematical text and verification programs are unchanged.

[Read the paper](paper-seven.pdf) | [TeX source](paper-seven.tex) | [Research history and attribution](PROVENANCE.md)

## Main result

For the cubic Appell polynomial defined on page 1, two distinct pairs cannot collide at the same complex heat in any sufficiently large degree. Equivalently, the heat discriminant has exactly n(n-1)/2 distinct complex roots in every sufficiently large degree.

- **Theorem A, Sections 3-12:** Only finitely many degrees can be exceptional. The two fixed sets of prime quotients in Section 11 are chosen before the degree varies. Their largest member K gives a sufficient uniform cutoff log n >= 10 K^5.
- **Theorem B, Sections 13-14:** If there are exceptions, the *least* exceptional degree satisfies log n < 8000. This second estimate does not bound the last exception. Both logarithms are natural.
- **Appendix A:** The projected double commutator counts ordered pairs at a common heat, independently of the prime estimates.

The proofs are written arguments. They do not require an unpublished degree sweep, a private parent archive or an induction assumption in Theorem A. No all-degree exclusion or Lean certification of these theorems is claimed.

## Guide for the referee

1. Sections 7-8: check why the first minimizing index is strictly below the rank, including when p divides a quotient difference. Check independence of the full columns before bounding the last jet entry.
2. Section 9: track the common factor through normalization in (9). Mere equality of residues would not give the gap in (10).
3. Sections 10-12: check that the same nonzero number is used at every place and that the disjoint quotient windows charge each prime only once.
4. Sections 13-14: check where minimality first enters, the additional remainder type and the strict numerical margin against (14).

Section 1 and the provenance file distinguish the author's earlier calculations, results used in the proof, and related results compared with the work. Appendix B states the contributions.

## Reproduce the checks

Use this directory or unpack the original RC1 archive into a fresh directory. Each has its own manifest. Use an environment with Python 3.13 and python-flint 0.9.0. If the dependency is not installed, the setup command is:

```text
python -m pip install --only-binary=:all: python-flint==0.9.0
```

Run from the selected directory with assertions enabled:

```text
python -B verify.py
```

With the dependency installed, the replay runs offline. It checks the 11 payload hashes in [SHA256SUMS](SHA256SUMS), then runs four suites sequentially and compares every output line with [checks.txt](checks.txt). Hashes cover the exact bytes, including line endings.

| Suite | What is tested |
| --- | --- |
| [blocks.py](blocks.py) with [pencil.py](pencil.py) | Basis columns and four finite-field contact blocks, including a 630-dimensional matrix |
| [local.py](local.py) | Jet ranks, fractional scales and first minimizing indices |
| [transfer.py](transfer.py) | Quotient precision, low discriminants and a deliberately unsafe reduction |
| [budget.py](budget.py) | Rational bounds, prime-window classes and small discriminants |

These are finite tests of the calculations, not a replacement for the proof. The finite-field coincidences are controls, not characteristic-zero counterexamples.

## Rebuild the PDF

In a separate copy, with Tectonic 0.17.0 and the TeX bundle already cached, run:

```text
tectonic --only-cached --untrusted paper-seven.tex
```

The TeX source is self-contained. Rebuilding can change PDF metadata even when the rendered pages match. Run the hash check on the original extraction, not a rebuilt PDF.
