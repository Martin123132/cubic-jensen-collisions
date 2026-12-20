# Packing double roots of cubic Appell polynomials

**Martin Ollett | Research draft RC1 for independent review | 20 December 2026**

[Six-page paper](Packing-double-roots.pdf) · [TeX](Packing-double-roots.tex) · [Lean theorem](formal/TheoremA.lean) · [Proof map](formal/PROOF.md)

At one fixed heat, count the distinct double roots over the algebraic closure, not just the roots visible over the base field. In degree $n\ge4$, in characteristic zero or characteristic $p>n$, Theorem A proves

$$
8K\le 3n+2,\qquad q=0\ \Longrightarrow\ 8K\le 3n.
$$

All $\lfloor n/2\rfloor$ pairs occur at one heat if and only if $n=5$, $p=53$ and $q^3=-1$. This is a classification of full packing. It is not a claim that the constants in the inequalities are optimal.

## Guide for a reviewer

1. **Pages 1-2.** Check the distinction between geometric and rational roots. In the first factor lift, the indices are 1 through 4, including in characteristic 5.
2. **Page 3.** Check that equation (5) is differentiated before reduction modulo $A$. Equation (6) must still work when $L$ or $D$ vanishes. When $t=L=0$, the proof never infers constancy from a vanishing derivative.
3. **Page 4.** Check the specialization of the first subresultant by direct multiplication in (7). Both its coefficients must vanish. The converse includes all rotations of the nonsplit example.
4. **Page 5.** Compare the characteristic-zero count to Loureiro and Van Assche, Proposition 2.2 and (3.45). The example at 31 and the comparison modulo 24 explain the scope of the bounds. A count permitted by a weaker inequality need not occur.
5. **Page 6.** Compare the theorem against `Packing.theoremA` in [the final Lean file](formal/TheoremA.lean). The imported polynomial is identified over the complex numbers by `Packing.bridge`. The formal theorem covers the bounds and the equivalence; the historical comparison, discussion on page 5 and finite controls are separate.

## Reproduce the calculations

Run from this directory with Python 3.10 or newer. From a shell with GNU coreutils, `sha256sum -c SHA256SUMS` checks the archive payload after extraction. Keep original line endings.

- `python -B formal/controls.py` uses only the standard library. Compare the output with [controls.txt](formal/controls.txt). This checks selected quadratic extensions, including all three exceptional parameters in characteristic 53.
- `python -B examples.py` uses SymPy (tested with 1.14.0). It checks the three field examples, equation (7), its subresultant identification and the 24 residue classes. The degree-11 check uses the polynomial gcd, since even a quadratic extension misses the three roots of the irreducible cubic.
- For the PDF, run `tectonic Packing-double-roots.tex --outdir PATH_TO_EXISTING_SCRATCH_DIRECTORY`. Build metadata and font versions may change the PDF bytes.

## Replay the formal proof

The 11 packing modules and reference transcript are unchanged from review. For the parent, use the **appell-powers directory** from [the public RC2 commit](https://github.com/Martin123132/cubic-jensen-collisions/tree/dd4b871939be67bed506a6da37f2923f9dd1de26/appell-powers), including its `SHA256SUMS` and `formal` subdirectory. In a checkout of this release that directory is already present at `../appell-powers`. If using just the RC1 ZIP, obtain the parent from the linked commit before replaying Lean.

Use Git, Lean 4.34.0-rc2 (`6a10ac8c22beadecabdbb0919c2b50214762f91d`), and a trusted prebuilt Mathlib checkout at `85e3a25e006c35636f0e53b0e9296caca2685bc0`. The packages directory must contain Mathlib (folder `mathlib`) and its sibling packages, not just the Mathlib checkout itself. Use absolute paths in place of the three placeholders:

```text
python -B formal/replay.py --a8 "PATH_TO_APPELL_POWERS" --packages "PATH_TO_LAKE_PACKAGES" --lean "PATH_TO_LEAN_EXECUTABLE" --workers 2
```

The [replay](formal/replay.py) verifies the parent manifest hash and 75 parent Lean sources. It compiles only the required 31 parent modules and 11 packing modules, in isolation, and compares the output to [replay.txt](formal/replay.txt). It trusts the prebuilt Mathlib binaries and does not rebuild them. The expected last line is:

```text
PASS 42 files, 85 reports including 12 packing reports.
```

The paper credits Martin Ollett, OpenAI Codex, ChatGPT and Dot by contribution. AI-assisted checking and a Lean replay are not independent human peer review.
