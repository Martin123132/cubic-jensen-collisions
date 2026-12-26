# Research history and contributions

**Martin Ollett | Paper thirteen | Private research draft RC1 | 26 December 2026**

[Sharp two-way stability for sextic roots and collision times](paper-thirteen.pdf)
compares two moving lists of initial positions with two moving lists of
complex collision times. Both lists retain multiplicities. A single reflection
may be chosen for all initial positions. There is no such sign choice for time.

## Development of the question

This continues [paper twelve's dated research record](https://github.com/Martin123132/cubic-jensen-collisions/blob/624c572ef866fbbbce367516f21f58f135ad7d6b/sextic-timing/PROVENANCE.md).
The dates document work leading to the problem. They do not backdate
the new estimates. In particular, earlier computations and a later theorem
can share a method without either being a proof of the other. A commit
timestamp alone establishes neither public priority nor who read whom.

| Date of record | Evidence and scope |
|---|---|
| November 2025 | [7 November flow proposal](https://github.com/Martin123132/Motion-TimeSpace-/blob/38379798ac81a65fc0b99c17084fe7dfbabdb38f/The%20Riemann%20%CE%B6%E2%80%93Function) and [29 November, §2.3(b)](https://github.com/Martin123132/Motion-TimeSpace-/blob/308abd8a20f974c84f510b402efef960773b5499/THE%20RIEMANN%20HYPOTHESIS%20AS%20A%20GEOMETRIC%20INVARIANCE%20PRINCIPLE#L110-L122). The question of moving zeros was explicit. The implicit velocity formula requires a simple root. The proposed planar Laplacian is not the one-dimensional heat operator of this paper. |
| January 2026 | [12 January study](https://github.com/Martin123132/Motion-TimeSpace-/blob/53f9fe2fe502746415d6e0d71601b95b21748e3e/Zero%20Stability%20of%20the%20Riemann%20%CE%BE%E2%80%93Function%20Under%20Admissible%20Smoothing%20Operators%20A%20Numerical%20Elimination%20Study), [13 January geometry](https://github.com/Martin123132/Motion-TimeSpace-/blob/2653279e56a37c8e898c2a07813c05b7b1a64d78/Renormalization-Flow%20Geometry%20of%20Riemann%20Zeta%20Zeros) and [14 January experiments](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/1be186bff9b481de1278419b838ce18b92664113/part%201). The project compared multiplication with convolution, tracked shifts and tested a semigroup. These are numerical investigations, not a proof of invariance or a claim to have introduced Gaussian heat flow. |
| 11 July 2026 | [Hermite cluster splitting](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/a78d6926d894efbc4de403399feb5dde0aca4c58/outputs/jensen_window_pf_newman_positive_boundary_attainment_lemma.md#L55-L75) and the [double-zero calculation](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/a78d6926d894efbc4de403399feb5dde0aca4c58/outputs/jensen_window_pf_scaled_double_zero_boundary_layer_lemma.md#L42-L66). For fixed shift, the latter gives the leading time displacement $\rho/(8D)$ and an external-field correction at order $D^{-2}$. This is the double-root case. |
| Note dated 26 July, committed 1 August | [Single-cluster discriminant and orientation](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/16e17f533b59ada6ec8fd331e37756e8b27fb3ac/outputs/jensen_window_pf_newman_first_jet_winding_gate.md#L16-L32). It computes $(2\tau)^{\binom{m}{2}}\prod_{i=1}^m i^i$ for one Hermite cluster. This is not a claim to the general multi-centre formula. |
| Notes dated 3 August, committed 13 August | [Leading arbitrary-multiplicity layer](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_jensen_boundary_layer_gate.md#L9-L41) and [secondary cubic layer](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_secondary_cubic_layer_gate.md#L7-L46). Cancellation of the leading quadratic term leads to the $D^{-4/3}$ time correction at multiplicity at least three and the fixed cubic Appell model. The later uniform finite approximation is a separate step. |

The six early Motion-TimeSpace records identified in the [existing public chronology](https://github.com/Martin123132/cubic-jensen-collisions/blob/30bb07b7e71f888004a5e471fd118966c6e6dbe1/quartic-separation/PROVENANCE.md) retain the same Git blob identities through the May and June reorganizations. The first surviving text is the 8 November revision of the 7 November proposal. The archive moves are not the start dates.

## What the argument uses

- **Ollett, paper ten.** [Sharp global recovery of sextics from heat collisions](https://github.com/Martin123132/cubic-jensen-collisions/blob/39a702f6c0c5e7da109fce0fddef1d01d954c93b/sextic-recovery/paper-ten.pdf) supplies the chart, normalized sextic record and identification through twelve nonleading coefficients. These are proof dependencies. Its real-root interval tools are reused; the signs for this family are proved here.
- **Ollett, paper eleven.** [The sharp stability jump for sextic heat records](https://github.com/Martin123132/cubic-jensen-collisions/blob/56f7308261a9223a6539086d8ea8c6d3b8aafdca/sextic-stability/paper-eleven.pdf) supplies the invariant differential calculation used by paper twelve off the even locus. Its full-record 1/5 compares coefficient vectors, not root positions and times. Its documented adaptation of Jin's example is not the five-root example here.
- **Consulted framework.** Seokho Jin, [Collision-Time Discriminants for Polynomial Heat Flow and Rational Burgers Flows: Generic Recovery and Singular Inverse Moduli, v1](https://hexagonmath.org/pdf/2612.05909v1), equation (9), Proposition 2.2 and Corollary 4.5: matching metric, Vieta comparison and local full-rank inverse argument. Section 5 is relevant to the distinction between coefficient and timing errors.
- **Ollett, paper twelve.** [Theorem A](https://github.com/Martin123132/cubic-jensen-collisions/blob/624c572ef866fbbbce367516f21f58f135ad7d6b/sextic-timing/paper-twelve.tex#L66-L78) is the input to Section 2. The [formal declaration](formal/inverse/FullTiming.lean) gives the coefficient estimate after one global reflection. The forward estimate in Section 8 does not use it. The two proofs share a multiset matching lemma.

## Comparisons, not assertions of dependence

- The outer factor in (5) is the singleton-cluster polynomial. With clock reversed, [Schubr, LO-2026-0466, edition 1, Theorem 1.1(b)](https://research.luminaryoddities.org/LO-2026-0466/v/1/files/Singleton_Heat_Discriminant_Log_Concavity.pdf#page=2) gives the six coefficients 1, 30, 435, 3780, 19440, 46656, before the factor 86400000 and alternating signs. See also [LO-2026-0726, edition 3, (5.4)](https://research.luminaryoddities.org/LO-2026-0726/v/3/files/heat_flow_collision_times_variance_radius_ed3.pdf#page=11). No claim is made to this limiting polynomial.
- For the inner factor, [Jin (36)](https://hexagonmath.org/pdf/2612.05909v1#page=23) and [(39)–(47)](https://hexagonmath.org/pdf/2612.05909v1#page=24) give the same eleven coefficients of A after setting the shifted heat to s − 1/2 and the reduced quintic parameters to (0, 1/4, 1). The two limiting-factor comparisons were identified in the comparison audit. They are not a claim that the signed pair was derived from those formulas.
- [Sokal's 2023 slides, 12–13 and 21–24](https://mediacentral.ucl.ac.uk/assoc_files/0HiI68e9.pdf?token=b8d9Efa6#page=39) give earlier Hermite and cluster formulas. The July work above is part of this programme, not a claim to have introduced that product.
- The obstruction to a larger forward exponent follows by scaling and is consistent with [Jin, Theorem 5.3](https://hexagonmath.org/pdf/2612.05909v1#page=19). A comparison to one fixed profile is different from an estimate for arbitrary pairs as both degenerate. See also [Remark 5.6](https://hexagonmath.org/pdf/2612.05909v1#page=20).
- For real-rooted inputs, [Schubr, LO-2026-0744, edition 4, Theorem 7.1(d)](https://research.luminaryoddities.org/LO-2026-0744/v/4/files/collision_free_time_interval_polynomial_zeros_heat_flow_uniform_degree_ed4.pdf#page=18) bounds the first real loss of hyperbolicity via a spacing. Section 7 there uses the plus-time convention. Our proof uses the compact-minimum argument in Sections 6–7, including for complex polynomials at intermediate times.

## Contribution of this paper

On the inverse side the additional step in the upper bound is to keep one
factor uniformly away from zero after normalisation. The sharpness argument
places five roots in a shrinking cluster while the sixth fixes the global
sign. It compares all fifteen perturbed times, not just the two limiting
polynomials: every signed change first occurs at order five, and the matching
is forced. The common dilation puts both inputs on the same coefficient slice.

In the forward direction the estimate, including multiplicities, is the
main point rather than the value of the scaling ceiling in isolation.
The proof obtains a collision from a small value and derivative, handles
loss of degree, and matches whole time lists by following a path of
matched spatial positions. Section 10 gives an explicit pair with disjoint
simple time records and exact timing cost on that slice.

The first written argument was recorded on 25 December 2026. The two
formal proof chains were completed on 25–26 December. The forward example
in the initial calculation differs from the one selected for this paper;
the [verification guide](README.md) distinguishes them. The provenance
record separates mathematical inputs from later comparisons in both
directions. It makes no assertion about exclusive priority.

## Authorship and verification

Martin Ollett directed the research and selected the problem.
[OpenAI Codex](https://openai.com/codex/) contributed mathematical
arguments, formal proofs, computational certificates, checking tools and
manuscript drafting. Exact model versions were not consistently recorded.
Dot provided separate AI-assisted reviews of the component proofs. Such
checks are not independent human peer review or a verdict on this manuscript.

The formal source trees preserve the reviewed proof files and the
[existing MIT notice](formal/LICENSE). Numerical examples, the literature
comparisons and this history are not premises of the Lean proofs.
