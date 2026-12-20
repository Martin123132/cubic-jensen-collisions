# Quartic separation and triple contacts of cubic Appell polynomials

**Martin Ollett | Research draft RC4 for independent review | 20 December 2026**

[Eight-page paper](Quartic-separation.pdf) | [TeX source](Quartic-separation.tex) | [Formal proof map](FORMAL-SCOPE.md) | [Lean transcript](formal/replay.txt)

This directory includes all project sources required by the proof. No other research packets or project checkouts are needed.

## Where this paper came from

Martin Ollett's [November 2025 notes](https://github.com/Martin123132/Motion-TimeSpace-/blob/308abd8a20f974c84f510b402efef960773b5499/THE%20RIEMANN%20HYPOTHESIS%20AS%20A%20GEOMETRIC%20INVARIANCE%20PRINCIPLE#L111-L127) already ask how a zero moves under a flow. The [dated research record](PROVENANCE.md) follows that question from Motion-TimeSpace through Gaussian smoothing, Hermite clusters and the finite-Jensen cubic model to the quartic perturbation studied here. It distinguishes earlier experiments from the theorems and general results cited in this paper.

## Reading guide

1. **Theorem A, pp. 1-3.** For each fixed degree, the prescribed fourth-order perturbation separates every complex heat root for sufficiently small nonzero perturbations. Check the slope at a double location and the degree count that rules out further branches. The heat count specializes the formula of [Koide, Section 2.2, p. 4](https://doi.org/10.6084/m9.figshare.35231329.v1) and [Schubr, Lemma 3.1, equation (3.1)](https://research.luminaryoddities.org/LO-2026-0467/v/1/files/Hermite_Collision_Classification.pdf#page=5), with time variable $u=-2h$.
2. **Theorem B, pp. 4-5.** The same multiplicity formula gives heat order three under spatial isolation. For the splitting law, a single disk works for all tolerances. The constant in (8) is signed and depends on the original quartic parameter; the exponent by itself is classical.
3. **Theorem C, p. 6.** Distinguish the local cubic, the fourth Taylor coefficient of the full discriminant, and its first nonzero coefficient. In (13) the residual moves. Neither the vanishing case nor the order formula requires division by a vanishing residual.
4. **Examples and formal scope, pp. 7-8.** The quartic is an actual family member. The second product on p. 7 is an algebraic test, not an example of simultaneous Appell collisions.

## Check the payload

Run from the extracted `quartic-separation` directory, before generating extra files there. Python 3.10 or newer suffices for the manifest and Lean driver. The exact controls additionally use SymPy 1.14.0. The scripts do not install dependencies.

```text
python -B verify.py
python -B verify.py --controls
```

The first command compares all payload hashes and the inventory against [SHA256SUMS](SHA256SUMS). The second repeats that check and runs the four scripts in [checks](checks) sequentially in a temporary directory, comparing their outputs with the bundled transcripts. An internal manifest detects changed files, not the identity of a sender.

## Rebuild the Lean proof

Use Git, the real Lean 4.34.0-rc2 executable at commit `6a10ac8c22beadecabdbb0919c2b50214762f91d` and a trusted, prebuilt Mathlib checkout at commit `85e3a25e006c35636f0e53b0e9296caca2685bc0`. The [toolchain pin](lean-toolchain) and [Lake dependency pin](lakefile.toml) describe the environment. The compiler runs in a temporary directory; point to the actual binary, not an unconfigured toolchain selector.

Pass the absolute path to the parent of `mathlib` and the sibling packages `batteries`, `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient` and `plausible`. Each must have its compiled library in `.lake/build/lib/lean`. To provision a separate environment, the two pin files can be copied into an empty scratch project for Lake dependency setup. The pins are not a substitute for the following replay.

```text
python -B formal/replay.py --packages "PATH_TO_LAKE_PACKAGES" --lean "PATH_TO_LEAN_EXECUTABLE" --workers 2
```

The [driver](formal/replay.py) verifies the compiler version and commit, Mathlib revision, import closure and source hashes. It recompiles every project module from source, with at most two single-threaded compilers. It compares the complete ordered declaration and axiom output to the reference, ignoring the host platform in the compiler banner. The reference ends with:

```text
PASS 88 Lean sources, 216 axiom reports.
```

The replay trusts the compiler and the prebuilt external libraries. It neither rebuilds Mathlib nor verifies its binaries from source. Finite checks and formal verification are different kinds of evidence; the proofs do not read the examples or their outputs.

## Typeset the paper

Use an existing output directory outside the extracted package. The build uses Tectonic with a populated resource cache:

```text
tectonic --only-cached --outdir "PATH_TO_SCRATCH_DIRECTORY" Quartic-separation.tex
```

The reference is eight A4 pages. PDF metadata, fonts and TeX distributions can affect byte identity. See p. 8 for authorship, AI contributions and references. No claim of independent human peer review is made.
