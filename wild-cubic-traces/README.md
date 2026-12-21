# The precision of cubic trace forms in a wild Eisenstein family

**Martin Ollett | Research draft RC1 for independent review | 21 December 2026**

[Read the paper](Cubic-trace-precision.pdf) · [TeX](Cubic-trace-precision.tex) · [Proof map](FORMAL-SCOPE.md) · [Lean transcript](formal/replay.txt)

How much of a local field can you recover from the values of the trace of a cube, given only to finite precision and without knowing which vector is the identity?

In this family the exact answer is **$2t+2$ base-$p$ digits** for degree $p^t$. At $p=7$, degree $49$, the six labels give one class through digit three, three pairs at digits four and five, and six distinct classes at digit six. The first two digits are identically zero.

## Two ways to read the result

- **Classification (Theorem A, p. 1).** The trace recovers a truncated ring and a functional. The functional can tell two labels apart even when their truncated rings agree. Sections 2–4 identify the relevant ring length and explain the intermediate cube condition.
- **Construction (Theorem B, p. 2).** One explicit integral change of basis works at all intermediate precisions. Sections 4–5 determine its least exponent within the specified family and show why requiring equality of weights would be too strong. The example on page 5 tests the sign of the correction modulo 125.

The equivalence uses one invertible linear substitution on the entire reduced integer ring. There is no output multiplier. The field statements concern only the family in equation (1).

## Check the release

Run from a clean copy of this directory using Python 3.10 or newer. Retain the original file bytes and line endings.

```text
python -B verify.py --controls
```

This checks [SHA256SUMS](SHA256SUMS), the file inventory and two exact, standard-library arithmetic suites against their supplied outputs. Omit `--controls` for the integrity check alone. Neither suite is a premise of the formal proof.

## Replay the formal proof

The release includes all project sources. It needs Git, Python, Lean `4.34.0-rc2` (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`) and a prebuilt Mathlib checkout at `85e3a25e006c35636f0e53b0e9296caca2685bc0`. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) pin the external environment. For a new environment, use these two files in a separate scratch directory for dependency setup. Do not create build files in this release directory.

```text
python -B formal/replay.py --packages "PATH_TO_LAKE_PACKAGES" --lean "PATH_TO_LEAN_EXECUTABLE"
```

Pass the directory containing the compiled `mathlib`, `batteries`, `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient` and `plausible` checkouts. The [driver](formal/replay.py) compiles the project sources from scratch in a temporary directory, checks the declaration list and matches the entire transcript. It checks the compiler version and commit and Mathlib HEAD, not the provenance of the prebuilt libraries. It uses one compiler at a time, with a 4800 MB compiler limit, 240 seconds per module and a 2100-second total deadline.

```text
PASS: 39 modules; 219 axiom reports.
```

## Typeset and cite

Use an existing output directory outside the release and Tectonic with a populated cache:

```text
tectonic --only-cached --outdir "PATH_TO_OUTPUT" Cubic-trace-precision.tex
```

The supplied PDF is seven A4 pages. Metadata and font installations may change rebuilt PDF bytes.

Martin Ollett. *The precision of cubic trace forms in a wild Eisenstein family*. Research draft RC1, 21 December 2026.

Ollett initiated and directed the research. OpenAI Codex contributed to proofs, Lean formalisation, computation and writing. See page 7 for contributions and references. The release does not claim independent human peer review.
