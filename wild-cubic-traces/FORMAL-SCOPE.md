# Proof map for independent review

The paper gives a mathematical proof. The accompanying formalisation proves the statements below, not a transcription of the prose. Start at [Complete.lean](formal/Complete.lean) and [Uniform.lean](formal/Uniform.lean). All 38 mathematical modules appear once in the combined build; [Audit.lean](formal/Audit.lean) imports both endpoints.

## Theorem A · WildTrace

| Question | Source and entry point |
| --- | --- |
| Are these full integer rings? | [Bridge](formal/Bridge.lean), `field_bridge`; [Integers](formal/Integers.lean) |
| Is the equivalence really a single map with unchanged output? | [FieldLaw](formal/FieldLaw.lean), `graph_iff`, `same_iff`, `pairwise` |
| What is the test and what is counted? | [Precision](formal/Precision.lean), `criterion`, `number`; [Classes](formal/Classes.lean), `class_count` |
| When do the fields and truncated rings separate? | [Fields](formal/Fields.lean), `fields_iff`; [Cutoff](formal/Cutoff.lean), `ring_cutoff` |
| Is the last digit necessary for every allowed prime? | [Complete](formal/Complete.lean), `witness`, `first_complete`, `complete` |

The formal graph compares integral representatives of the ordinary field trace. The field bridge identifies the image of the integral presentation as precisely the integral elements. The quotient by actual equivalence is counted, rather than a partition defined by the desired answer.

[Rigidity](formal/Rigidity.lean) recovers the unit and ring isomorphism after polarisation. The map need not send one to one. [Slope](formal/Slope.lean) and [Digit](formal/Digit.lean) treat the last visible layer; [Early](formal/Early.lean) treats the dual numbers separately. [Compact](formal/Compact.lean) and [Roots](formal/Roots.lean) pass from finite solutions to an integral root instead of using the displayed Hensel calculation. Maximal-ideal length and ordinary digit count are different variables.

## Theorem B · WildTrace.Explicit

| Question | Source and entry point |
| --- | --- |
| What is the corrected weight? | [Symmetry](formal/Symmetry.lean), `WildTrace.Digit.symmetry`; [IntegralWeights](formal/IntegralWeights.lean), `ratio_eq` |
| Is the map fixed before reduction? | [Compatible](formal/Compatible.lean), `integralMap`, `compatible`, `Works`, `Strong` |
| Is testing in the radical quotient necessary? | [Transport](formal/Transport.lean), `preserves_iff` |
| Are the exponents sharp? | [Pointwise](formal/Pointwise.lean), `orders`, `pointwise`; [Uniform](formal/Uniform.lean), `uniform`, `single_multiplier`, `least_both` |
| Does the weight error actually survive? | [Closed](formal/Closed.lean), `trace_index`; [Defect](formal/Defect.lean), `exact_saving` |

In [Tests](formal/Tests.lean), `Test P q k distinct` gives the congruence as a sufficient condition, with necessity under the distinct-label hypothesis. It does not assert sharpness for equal labels. The theorem optimises the nonnegative integer exponent for the stated scalar and power-basis identification, not the complexity of arbitrary matrices. The formal defect statement concerns the reductions in the middle range. It records nonvanishing separately from association to the indicated power.

## Suggested checks

1. At $t=1$ there is a single intermediate digit. At $p=5$ every nonzero residue is a cube; this does not remove the final separation of fields.
2. Test equality first in the common quotient, then in the ambient ring. [The multiplier checks](checks/multipliers.py) include substitutions that agree on the identity vector but fail elsewhere.
3. [The precision checks](checks/precision.py) include deliberately incomplete weights and perturbed generators. Counts of monomial index sums are not counts of independent fields or exhaustive searches over linear maps.

The [reference log](formal/replay.txt) contains 159 classification reports and 60 construction reports. The allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite computations are separate from these proofs.
