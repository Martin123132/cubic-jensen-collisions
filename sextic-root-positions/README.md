# Sharp two-way stability for sextic roots and collision times

**Martin Ollett | Paper thirteen | Private research draft RC1 | 26 December 2026**

[Read the paper](paper-thirteen.pdf) | [TeX source](paper-thirteen.tex) |
[Research history and contributions](PROVENANCE.md) | [Offline verifier](verify.py)

A sextic has six initial root positions and a record of fifteen complex
collision times. Matching the two lists of times is a different problem
from comparing the coefficients of the polynomials they define. The two
directions of the root-position problem have different sharp powers.

| Direction | Uniform estimate | Best exponent on bounded sets |
|---|---|---|
| Matched times to centred sextic positions | $d^5 \le C R^3 T$ | 1/5 |
| Sextic positions to matched times | $T^3 \le C R^5 d$ | 1/3 |
| Positions to matched times in every degree $n\ge 2$ | $T \le C_n R^{2-2/n} d^{2/n}$ | 2/n |

Here $R$ bounds the moduli of the roots of both sources, $d$ is the
optimal spatial bottleneck up to one global reflection, and $T$ is the
optimal bottleneck of all complex collision times, counted with
multiplicity. All inputs are monic. The forward estimate needs no centring.

**Two different examples.** In Sections 3–5, five initial roots approach
one point and a sixth prevents a change of sign. In Sections 9–10, six
initial roots stay separated but their limiting polynomial develops a
sixfold root at time one. The forward pair realises every sufficiently
small prescribed timing cost exactly. Both examples can be chosen with
six distinct real initial roots, the same coefficient of degree four
equal to −15, and fifteen distinct complex times per input. The two
lists are also disjoint. Neither estimate requires simple roots or times.

## Formal proof map

The directions are verified in separate Lean builds, not one combined
declaration. The effective heat polynomial is the same: see
[the degree-six identity](formal/forward/SixBridge.lean). Each build
uses actual discriminant roots with multiplicity.

| Paper | Entry points | Axiom reports |
|---|---|---:|
| Sections 3–5, signed comparison | [family_law](formal/inverse/FamilyLaw.lean), [exact_cost](formal/inverse/Spatial.lean), [seventh-order terms](formal/inverse/Seventh.lean) | [176](formal/R2-axioms.txt) |
| Section 5, fixed coefficient | [inverse_sharp](formal/inverse/InverseSharp.lean), [Admissible](formal/inverse/Restrictions.lean), [priced](formal/inverse/FixedTimes.lean) | [62](formal/R3-axioms.txt) |
| Section 2, positive inverse and endpoint | [inverse_bound and exact_exponent](formal/inverse/AllPairs.lean), [matching_law](formal/inverse/MatchingLaw.lean) | [69](formal/R4-axioms.txt) |
| Sections 6–8, nearby collision | [approximate_double_root](formal/forward/Approximate.lean), [trial_time](formal/forward/Transport.lean), [degree loss](formal/forward/Drop.lean) | [64](formal/R5-axioms.txt) |
| Sections 6 and 8, positive forward estimate | [time_degree](formal/forward/ActualTime.lean), [forward_bound and sextic_cube](formal/forward/ForwardLaw.lean) | [91](formal/R6-axioms.txt) |
| Sections 9–10, forward sharpness | [prescribe](formal/forward/Family.lean), [restricted_six](formal/forward/Classes.lean), [sharp_forward and sharp_restricted](formal/forward/Spectrum.lean) | [74](formal/R7-axioms.txt) |

The written proof uses the component-counting argument in Section 2.
The corresponding Lean matching lemma uses separating circles and locally
constant counts. Section 6 gives the classical leading coefficient
for context; the Lean argument needs only its nonvanishing and independence
of the source. Section 11's numerical enclosures are separate arithmetic
certificates, not Lean hypotheses.

## Offline replay

Unpack the ZIP. Use Python 3.11+ with SymPy and mpmath (tested with
1.14.0 and 1.3.0, respectively). From the extracted directory run:

```text
python -B verify.py --files-only
python -B verify.py --lean PATH_TO_LEAN --packages PATH_TO_LAKE_PACKAGES --jobs 2
```

The first command checks the payload manifest, the named declaration
inventory, all six saved axiom reports and all nine arithmetic transcripts.
It does not compile Lean. Both commands accept `--packet PATH_TO_ZIP`
to verify every archive entry against the extracted files.

The second also builds 97 inverse and 64 forward module instances in
separate fresh temporary directories, including inherited proofs and
the six audits. Do not flatten the trees into one folder: Heat, Contact,
Family and Labels have different meanings in the two builds. The verifier
allows one worker by default or two on request. The 536 named declarations
must reproduce their reports with only propext, Classical.choice and
Quot.sound permitted. No native decisions are used.

Use Lean 4.34.0-rc2 (commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`)
and an existing Lake packages directory with prebuilt Mathlib at commit
`85e3a25e006c35636f0e53b0e9296caca2685bc0` and built dependencies.
The verifier checks the Mathlib Git revision and the Lean version. It
neither downloads packages nor rebuilds Mathlib.

## Reading the controls

[Initial symbolic](checks/R1/check.py), [integer interpolation](checks/R1/integer.py)
and [stress](checks/R1/stress.py) checks accompany the written development.
The earlier R1 forward control uses $V_6+c h^6(1+x)$ for $c=1,2$.
Its limiting timing constant is **not** the one in Section 11.
The [R7 check](checks/R7/controls.py) tests the paper's pair
$V_6+h^5x+ch^6$ for $c=0,1$, including the exact integer matching
certificate. The inverse example is the same throughout.
See also the [signed controls](checks/R2/controls.py),
[fixed-slice calibration](checks/R3/controls.py),
[inverse matching](checks/R4/controls.py),
[degree-drop tests](checks/R5/controls.py) and
[forward determinant checks](checks/R6/controls.py).

## Typesetting

With cached Tectonic resources, use a separate existing output directory:

```text
tectonic -C --untrusted --outdir OUTPUT_DIRECTORY paper-thirteen.tex
```

PDF metadata may vary. OpenAI Codex contributed mathematics, formalisation,
computation and drafting. See the [contribution record](PROVENANCE.md).
The draft is for independent review, not a report of human peer review.
