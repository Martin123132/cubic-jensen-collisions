# Sharp Lipschitz recovery of sextics from unlabelled collision times

**Martin Ollett | Paper twelve | Research draft RC2 | 25 December 2026**

[Read the paper](paper-twelve.pdf) | [TeX](paper-twelve.tex) |
[History and contributions](PROVENANCE.md) | [Sharp spectrum in Lean](formal/SharpLaw.lean)

The same fifteen complex collision times can be compared as two lists matched
with multiplicity, or via the coefficients of the monic polynomials they
define. For centred monic sextics the sharp uniform inverse exponent changes
from **1/5 for the complete coefficient record to 1 for the matched times**.

- **Theorem A.** On each bounded coefficient set the distance between two inputs, up to one reflection, is at most a constant times the optimal timing error. This includes repeated times and complete collapse.
- **Theorem B.** On the same dilation orbit at a common heat, matching corresponding entries is exactly optimal, including when one scale vanishes.
- **Theorem C.** Against one fixed reference, every sufficiently small timing error is attained exactly with a source error of the same order. Both inputs have six distinct real roots, fifteen distinct complex times and the same coefficient of degree four.

The estimate concerns source coefficients, not labelled initial roots. The constant can depend on the coefficient bound. No global numerical reconstruction constant is asserted.

**RC2.** Section 9 now compares Theorem A and the fixed reference in Theorem C with [Jin's Theorem 5.5 and Remark 5.6](https://hexagonmath.org/pdf/2612.05909v1#page=19). The theorem statements, Lean files and arithmetic checks are unchanged from RC1.

## Where to check the proofs

| Paper | Formal entry points |
|---|---|
| Observations and metric | [Bottleneck](formal/Bottleneck.lean), [FullTiming](formal/FullTiming.lean): `timeDist`, `sourceDist` |
| Section 2 and equation (2) | [PureRow](formal/PureRow.lean), [NonEven](formal/NonEven.lean), [Punctured](formal/Punctured.lean): `punctured_timing` |
| Sections 3 to 5 | [Census](formal/Census.lean), [Slopes](formal/Slopes.lean), [Reflection](formal/Reflection.lean), [ThreeDiscLaw](formal/ThreeDiscLaw.lean): `even_timing_bound` |
| Section 6, Theorem A | [CompactPairs](formal/CompactPairs.lean), [WeightedLaw](formal/WeightedLaw.lean): `weighted`; [MeanShift](formal/MeanShift.lean), [FullTiming](formal/FullTiming.lean): `global_timing` |
| Section 7, Theorem B | [RadialTiming](formal/RadialTiming.lean): `radial_timing`; [Collapse](formal/Collapse.lean): `sharp_collapse` |
| Section 8 | [FifthRecord](formal/FifthRecord.lean): `fifteen`; [RealArc](formal/RealArc.lean): `Regular`, `regular_path` |
| Section 9, Theorem C | [Prescribed](formal/Prescribed.lean): `prescribed`; [SharpLaw](formal/SharpLaw.lean): `necessary_modulus`, `local_failure`, `spectrum` |

## Offline replay

Unpack the ZIP. Use Python 3.11 or later with SymPy (tested with 1.14.0).
The first command checks the payload hashes, stored declarations and axiom
reports and reruns all six exact checks. It does **not** compile Lean.
The second performs the same checks and a fresh compilation in a temporary
directory. Both commands can take `--packet PATH_TO_ZIP` to compare every
archive entry with the extracted files.

```text
python -B verify.py --files-only
python -B verify.py --lean PATH_TO_LEAN --packages PATH_TO_LAKE_PACKAGES --jobs 2
```

Use Lean 4.34.0-rc2 (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`).
The packages directory must contain the prebuilt Mathlib checkout
`85e3a25e006c35636f0e53b0e9296caca2685bc0` and its installed dependencies.
The verifier does not fetch packages or rebuild Mathlib. One worker is the
default, two the maximum. It builds 70 modules: 18 dependencies from papers
ten and eleven, 48 timing proof modules and four audit modules. Reports
must match exactly, with only standard Lean axioms allowed.

| Proof stage | Named reports | Separate arithmetic controls |
|---|---:|---|
| Even sources | [201](formal/T2-axioms.txt) | [T2](checks/T2/controls.py) |
| Non-even sources | [89](formal/T3-axioms.txt) | [T3](checks/T3/controls.py) |
| Global estimate | [63](formal/T4-axioms.txt) | [T4](checks/T4/controls.py) |
| Optimality | [42](formal/T5-axioms.txt) | [T5](checks/T5/controls.py) |

The two initial controls are [symbolic](checks/T1/check.py) and
[Newton-sum](checks/T1/newton.py) calculations. Arithmetic tests do not
enter the Lean statements. The formal proof of the pivot uses the exact
record row identities, not the Newton-sum transcript.

**Typesetting.** With Tectonic and resources already cached, use an existing
separate output directory to preserve the reviewed PDF:

```text
tectonic -C --untrusted --outdir OUTPUT_DIRECTORY paper-twelve.tex
```

The same rendering can have different PDF metadata. The distribution is
for independent review. OpenAI Codex contributed to the mathematics,
formal proofs, checks and writing; see the [contribution record](PROVENANCE.md).
