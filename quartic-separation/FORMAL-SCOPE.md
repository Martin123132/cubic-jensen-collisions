# From the paper to the Lean statements

All names below are relative to `CubicAppell`. In the transcript, `rootMultiplicity` is multiplicity at a specified point, `roots.toFinset` discards repetitions, and `ncard` counts distinct elements. The polynomial and analytic statements are over the complex numbers. The paper numbers refer to RC4. The [project chronology](PROVENANCE.md) and the single-cluster comparison on page 3 are background, not hypotheses of the Lean proofs.

## Theorem A: a prescribed separating direction

- [QuarticJet](formal/QuarticJet.lean): `Quartic.operator` gives the finite fourth-order exponential on the cubic polynomial. The order of arguments is `F m q r`. The variable of this polynomial is spatial.
- [Multiplicity](formal/Q1.lean): `Multiplicity.all_heats` identifies the order of `heatD m` with the number of distinct double locations, for every degree and every complex heat. [QSeries](formal/QSeries.lean) and [QFactors](formal/QFactors.lean) lift simple critical factors and count the resultant order. This directly proves the cubic-slice case of (5), not the full general formula of [Koide, Section 2.2, p. 4](https://doi.org/10.6084/m9.figshare.35231329.v1) and [Schubr, Lemma 3.1, (3.1)](https://research.luminaryoddities.org/LO-2026-0467/v/1/files/Hermite_Collision_Classification.pdf#page=5).
- [Total count](formal/QTotal.lean): `Multiplicity.total_contacts` gives (6). [QuarticDegree](formal/QuarticDegree.lean): `Quartic.fixed_degree` fixes both the degree and leading coefficient for every quartic parameter. `D_eval` and `outer_eval` identify the specializations of the two discriminants.
- [QuarticChart](formal/QuarticChart.lean): `Quartic.branch` supplies analytic functions with local uniqueness, not just tangent vectors. `Quartic.slope` in QuarticJet is $4a-64v^2$.
- [Quartic](formal/Quartic.lean): `Quartic.complete` accounts for every heat root; `quartic_separation` gives a positive radius for each degree, excluding the centre. `outer_order` gives nonvanishing as a polynomial and (3). The sum runs over distinct heats. The radius need not be uniform in degree.

## Theorem B: three heat roots, counted locally

- [TripleSpatial](formal/TripleSpatial.lean): `Triple.hit_iff` means multiplicity exactly three. `inner_order` proves the triple-root specialization of the Koide and Schubr formula (5): the heat order is at least three, with equality precisely under spatial isolation. `Alone` in [TripleResult](formal/TripleResult.lean) tests whether all common roots with the derivative equal the specified point.
- [TripleEuler](formal/TripleEuler.lean): `Triple.Hit.identity` and `Triple.Hit.regular` supply the nonzero derivative ratio. [TripleDivide](formal/TripleDivide.lean), [TripleScale](formal/TripleScale.lean), [TripleLift](formal/TripleLift.lean) and [TripleHeat](formal/TripleHeat.lean) rescale, lift and distinguish the three tracks. `Triple.coeff` is $-9/(2048r^2)$, where the Lean argument `r` is the base point $r_0$.
- [Triple](formal/Triple.lean): `Triple.splitting_law` fixes the disk before the error tolerance in (8). `three_branches` includes the signed local limit (9). The tracks use $s=t^3$; an analytic choice of a complex cube root around the full punctured disk is not a hypothesis.
- [TripleCover](formal/TripleCover.lean): `Triple.fourth_order` proves the lower bound four, with equality exactly for `Alone (D m r) v`. This is a condition on the other **heat** roots, not the spatial isolation hypothesis `Alone (F m v r) a`.

## Theorem C: the moving residual

- [LeadingSign](formal/LeadingSign.lean) and [LeadingResidual](formal/LeadingResidual.lean) handle the sign of the derivative resultant. `Triple.regular` takes the resultant of the residual with the derivative of the full heat polynomial, in that order.
- [Leading](formal/Leading.lean): `Leading.R0` removes the monic cube without normalizing the remaining leading coefficient. `full_limit` and `full_coefficient` give (12), including a possibly zero limit. `vanishing` gives the resultant criterion and the equivalent strict order inequality.
- [LeadingMoving](formal/LeadingMoving.lean): `Leading.moving_product` gives (14). `true_leading` constructs tracks and a nonzero residual leading term. `recover` divides by a factor with nonzero normalized limit. `from_residual` goes in the other direction given the residual asymptotic, without assuming the outer order. The theorem does not assign a universal positive residual order from its vanishing alone.

## Provenance and controls

The archive contains 58 unchanged modules from [Appell powers RC2](https://github.com/Martin123132/cubic-jensen-collisions/tree/dd4b871939be67bed506a6da37f2923f9dd1de26/appell-powers/formal), with their [MIT notice](formal/A8-LICENSE). The other 30 modules are `QSeries`, `QFactors`, `Q1`, `QTotal`, the nine `Quartic*` files, the thirteen `Triple*` files and the four `Leading*` files. The reference [transcript](formal/replay.txt) includes each filename and its SHA-256 hash. The import graph, not a new assumption, connects these modules.

- [Multiplicity controls](checks/multiplicity.py): 455 heat roots through degree 14, planted multiple locations, failures of hypotheses and a finite-field comparison.
- [Separation controls](checks/separation.py): differential and degree identities, synthetic equal-slope comparison and a quintic calculation modulo 53.
- [Splitting controls](checks/splitting.py): signed rescaling, quartic and quintic factorizations, and products with a second cluster.
- [Leading controls](checks/leading.py): direct Taylor coefficients at 24 represented triple locations in degrees 4-6, and planted products with total orders 4, 5, 6 and 8.

Only the contact assertion of the degree-four example is stated as `Triple.boundary`. The other example computations, comparison with a cubic-coefficient perturbation and historical attributions are explanatory rather than additional Lean claims. Finite-field and planted controls do not assert the existence of multiple distinct contacts for a complex cubic-slice polynomial.
