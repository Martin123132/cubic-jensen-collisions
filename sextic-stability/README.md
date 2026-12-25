# The sharp stability jump for sextic heat records

**Martin Ollett | Paper eleven | Private release candidate 1 | 25 December 2026**

[Read the manuscript](paper-eleven.pdf) | [TeX source](paper-eleven.tex) | [Research history and contributions](PROVENANCE.md) | [Lean theorems](formal/Spectrum.lean)

Ten measurements identify every real centred monic sextic up to reflection. The eleventh improves the best uniform inverse exponent from **1/9 to 1/5**. No further coefficient improves that exponent. Both thresholds persist if all six roots are required to be real and distinct.

| Inputs | No positive exponent | Sharp 1/9 | Sharp 1/5 |
|---|---|---|---|
| Real, including the six-simple-real-root restriction | 0 to 9 | 10 | 11 to 15 |
| Complex | 0 to 11 | None | 12 to 15 |

One measurement is one nonleading coefficient of the monic polynomial in heat, starting with the highest power. The theorem compares two varying inputs on any bounded coefficient set. It minimises the coefficient distance over a single reflection and controls it by a constant times the prefix error raised to the stated power. The constant can depend on the bound. There is no numerical condition number or claim about tracking individual roots.

## Reading the proof

| Paper | Check in Lean |
|---|---|
| Theorem A, including the endpoints | [Spectrum.lean](formal/Spectrum.lean): `S4.sharpJump`, `S4.realSpectrum`, `S4.complexSpectrum` |
| Observation, distance and quantifiers | [Measures.lean](formal/Measures.lean) and [StableSix.lean](formal/StableSix.lean) |
| Sections 3 and 4, the two possible limits | [StripSix.lean](formal/StripSix.lean), [ExceptionSix.lean](formal/ExceptionSix.lean), [AlignSix.lean](formal/AlignSix.lean) |
| Sections 5 to 7, the singular direction and the extra precision from row eleven | [RankSix.lean](formal/RankSix.lean), [SingularSix.lean](formal/SingularSix.lean), [ForceNine.lean](formal/ForceNine.lean) |
| Uniform estimate on bounded sets | [PowerSix.lean](formal/PowerSix.lean) |
| Sections 8 and 9, sharpness and the six-real-root witnesses | [Planted.lean](formal/Planted.lean), [ArcSix.lean](formal/ArcSix.lean), [OpenRoots.lean](formal/OpenRoots.lean), [SharpSix.lean](formal/SharpSix.lean) |

The complete dependency set is included: 20 Lean files from paper ten under [formal/deps](formal/deps), and 31 for paper eleven under [formal](formal), including [S4Audit.lean](formal/S4Audit.lean). The audit prints 236 named reports for the stability work. The reports include transitive dependencies and use only `propext`, `Classical.choice` and `Quot.sound`. There are no native decisions or arithmetic certificate assumptions. The historical comparisons are separate from the formal result.

## Offline replay

Extract the ZIP into its own directory. Run commands there. Python 3.13 was used; the verifier and arithmetic check need only the standard library. Neither mode downloads dependencies or writes compilation products into the release.

**Integrity and arithmetic only:**

```text
python -B verify.py --files-only
```

This checks the 59 hashes in [SHA256SUMS](SHA256SUMS), checks the stored [axiom transcript](formal/axioms.txt) against the source inventory and reruns the [arithmetic controls](checks/controls.py). Add `--packet PATH_TO_ORIGINAL_ZIP` to check the exact 60 archive entries against the extracted files as well. This mode does not compile Lean.

**Fresh Lean replay:** use a clean, prebuilt [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/85e3a25e006c35636f0e53b0e9296caca2685bc0) in a Lake project, its dependencies, Git, and [Lean 4.34.0-rc2](https://github.com/leanprover/lean4/commit/6a10ac8c22beadecabdbb0919c2b50214762f91d). The package directory is the one containing `mathlib` and its sibling packages, typically `.lake/packages`. Each compiled library is under the corresponding package's `.lake/build/lib/lean`. Use the actual Lean executable, not a launcher that selects a version based on the working directory.

```text
python -B verify.py --lean PATH_TO_LEAN --packages PATH_TO_PACKAGES --jobs 2
```

This runs the integrity and arithmetic checks first. It checks the compiler version and commit and the Mathlib Git revision, then recompiles all 51 supplied modules in a fresh temporary directory. It compares the live reports with the recorded ones. The verifier does not rebuild Mathlib or authenticate local changes to an external dependency. Omit `--jobs 2` for a serial build. The final line on success is `Clean paper eleven Lean replay PASS`.

**Independent arithmetic check:** the determinant program starts from the input coefficients, applies the finite heat exponential and evaluates 24,208 Sylvester determinants, without importing the proof's row identities. It checks two modified paths as negative controls and evaluates the real-root barriers. The [expected output](checks/checks.txt) reports orders **after** translation by heat -100; the table in Section 8 gives orders **before** translation. Prefix orders are unchanged, individual rows need not be. The code uses parameters $h=20x$ for (9) and $h=8x$ for (10).

**Typesetting:** with Tectonic and its resources already cached, run the following with a separate existing output directory. This preserves the reviewed PDF. A fresh PDF can differ in metadata.

```text
tectonic -C --untrusted --outdir OUTPUT_DIRECTORY paper-eleven.tex
```

OpenAI Codex contributed to the mathematical work, verification and writing. See Section 11 and the [provenance record](PROVENANCE.md) for the division of contributions and the comparison with Jin. This packet is for independent review, not a claim of human peer review.
