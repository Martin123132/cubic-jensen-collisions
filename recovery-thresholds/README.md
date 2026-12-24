# Two recovery thresholds for cubic Appell polynomials

Martin Ollett · Paper nine · **Research draft RC2** · 24 December 2026

[Read the paper](paper-nine.pdf) | [TeX source](paper-nine.tex) | [Research history and contributions](PROVENANCE.md) | [File hashes](SHA256SUMS)

A degree-six cubic Appell source can be identified up to reflection from the first six coefficients of its collision record. Yet for a nonzero cubic parameter, arbitrarily close to that source there are two genuinely different inputs that agree through coefficient eight. Coefficient nine separates the constructed pair. The distinction is between a single fibre and injectivity on a neighbourhood.

## Results

Fix degree n at least 3. The inputs are centred monic complex polynomials; the measurements are the coefficients of the monic heat discriminant in descending order, after the leading 1. Reflection sends P(x) to (-1)^n P(-x).

| Question | Shortest prefix | Sufficient coefficient indices |
| --- | ---: | --- |
| Identify one specified cubic Appell source up to reflection, including a = 0 | n | 1 and every index from 3 to n |
| Distinguish every pair in some neighbourhood of a cubic Appell source, a nonzero | 2n - 3 | Odd indices from 1 through 2n - 3 |

Both sufficient lists contain n - 1 entries. The prefix length is the last index read, not the number of selected entries.

**Full classification.** Use the log coordinates of equation (1). The length-n prefix identifies an arbitrary source up to reflection exactly when the coordinates at indices 3 through n are all zero or have just one nonzero entry, at an odd index. The coordinate at 2 is unrestricted. Section 4 constructs a competitor in every other case; Section 9 illustrates why one sign switch can require later repairs.

## Try the sextic

From the unpacked directory, use Python with `python-flint` installed. The following two commands use the same sparse indices 1, 3, 4, 5, 6, first as power sums, then as record coefficients.

```text
python -B checks/examples/inverse.py 6 0 -60 0 0 960
python -B checks/examples/inverse.py --coefficients 6 0 20 0 0 40
```

Both give tau = 0 and a^2 = 1, hence x^6 + 40 a x^3 + 40. The exact rational example tool tests the cubic model; a rejected record need not be impossible for a general polynomial.

## Where to check the proofs

| Paper | Lean declaration or source |
| --- | --- |
| Quadratic response, (9) | [equation_nine](formal/Time.lean#L224) and [quadratic](formal/Quadratic.lean#L83) |
| Catalan response and rank, (11) | [equation_eleven](formal/Catalan.lean#L225), [prefix_rank](formal/Rank.lean#L86) |
| Mixed derivative, (12) | [equation_twelve](formal/MixedDerivative.lean#L95) |
| Theorem A and model recognition | [exact_fibre and fixed_threshold](formal/FixedSource.lean#L104), [model_test](formal/Parameters.lean#L86) |
| Theorem B, including actual pairs below the threshold | [nonuniqueness](formal/Nonuniqueness.lean#L87), [sharp_local](formal/Threshold.lean#L86) |
| Theorem C, both directions | [classification](formal/Classification.lean#L97) and [extension](formal/Extension.lean) |

The Lean theorems concern record **coefficients**. Section 10 separates them from the written arguments about moments, the real slice, analytic conditioning and the count of arbitrary polynomial measurements. The formal proof does not assume distinct heat times. None of the arithmetic examples supplies a Lean premise.

## Replay from the repository

From the repository root, run the following command to compare the working files with the RC2 archive and replay the arithmetic checks:

```text
python -B recovery-thresholds/verify.py --checks-only --packet archives/recovery-thresholds-RC2.zip
```

## Replay from the unpacked ZIP

Extract the ZIP into a new directory. Work there, with the original ZIP one directory above it. Adjust the path if you renamed the archive. Use a normal, unoptimised Python interpreter. No other research packets or network requests are needed.

```text
python -B verify.py --checks-only --packet ../recovery-thresholds-RC2.zip
```

This checks the payload hashes, every ZIP entry, the three stage controls and all four example runs against their saved transcripts. Tested with Python 3.13 and python-flint 0.9.0. Add `--skip-flint` to omit only the four example runs. Omit `--packet` to check unpacked files without comparing the archive.

For the full replay, use Git, the [Lean 4.34.0-rc2 executable](https://github.com/leanprover/lean4/commit/6a10ac8c22beadecabdbb0919c2b50214762f91d) and a trusted, prebuilt [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/85e3a25e006c35636f0e53b0e9296caca2685bc0) with its dependencies. Replace the two placeholders with paths. The packages directory is the parent of the mathlib Git checkout and its sibling packages; their libraries should already be in each package's `.lake/build/lib/lean`.

```text
python -B verify.py --lean PATH_TO_LEAN --packages PATH_TO_LAKE_PACKAGES --packet ../recovery-thresholds-RC2.zip
```

[The verifier](verify.py) checks the compiler version and commit and Mathlib's Git HEAD. It compiles the 28 supplied sources serially in a fresh temporary directory, not Mathlib itself. It compares four axiom transcripts (24 + 89 + 68 + 79 = 260 reports). Only propext, Classical.choice and Quot.sound are allowed. There are no native decisions. Use the archive's original bytes: editing line endings changes hashes.

To rebuild the paper with a populated Tectonic cache, give an existing separate output directory:

```text
tectonic -C --untrusted --outdir PATH_TO_OUTPUT_DIRECTORY paper-nine.tex
```

Compare rendered pages and text rather than PDF timestamps. OpenAI Codex contributed mathematical and computational work, Lean proofs and drafting. The reviews of the precursor proofs and RC1 were AI-assisted, not human peer review. RC2 adds the reference to Jin’s Remark 3.4 beside equation (10); the Lean files and arithmetic checks are unchanged.
