# How the heat-flow project led to quartic separation

Martin Ollett | Research chronology for the fifth paper, 20 December 2026

The quartic perturbation in this paper acts on a specific polynomial that arose in Martin Ollett's earlier study of finite Jensen polynomials. The sequence of questions was: how do zeros move, what happens when they coincide, and can a perturbation tell two collisions at the same heat apart?

## The dated record

**Before the dedicated heat-flow repository.** The author reports several months of private work before opening the dedicated repository in January 2026. The earlier Motion-TimeSpace project also has a dated GitHub record. Dates below refer to commits, not to first discovery, independent verification of the claims in those files, or the date a repository became public.

**7 November 2025: a flow on the xi function.** [The Riemann zeta function, Sections 1.3-1.4](https://github.com/Martin123132/Motion-TimeSpace-/blob/38379798ac81a65fc0b99c17084fe7dfbabdb38f/The%20Riemann%20%CE%B6%E2%80%93Function#L30-L70) asks which zeros persist under a deformation of $\xi$. The [8 November update](https://github.com/Martin123132/Motion-TimeSpace-/commit/08efb346541ac88ac26c4caf904a2df1b9152609) adds numerical tests. The operator in the early text uses the planar Laplacian, which annihilates holomorphic functions by the Cauchy-Riemann equations. It is not the one-variable second derivative in this paper. The historical link is the question about zero motion, not a theorem about the Riemann hypothesis.

**20 and 29 November 2025: from pictures to a moving-root equation.** The [prime landscape](https://github.com/Martin123132/Motion-TimeSpace-/blob/28fe3be6fd6859d089ee913c58c921c8d66776f5/3D%20PRIME%20CURVATURE%20LANDSCAPE#L649-L714) compares a smoothed prime-pair field with an overlay of zeta data. It is exploratory, not a derivation of zeros from primes. A more direct connection is [Section 2.3(b) of the geometric invariance note](https://github.com/Martin123132/Motion-TimeSpace-/blob/308abd8a20f974c84f510b402efef960773b5499/THE%20RIEMANN%20HYPOTHESIS%20AS%20A%20GEOMETRIC%20INVARIANCE%20PRINCIPLE#L111-L127). Differentiating $f(s(\tau),\tau)=0$ gives $f_s s'+f_\tau=0$. For a simple root this determines $s'$. The identities in the present paper do not use the early claim that the velocity vanishes.

At a double root, $F_x=0$, so dividing by the spatial derivative would fail. Theorem A instead imposes both $F=0$ and $F_x=0$ and varies the quartic parameter $r$. Along the contact the first equation gives $F_q q'+F_r=0$. Now $F_q=F_{xx}\ne0$. This switch from the velocity of a simple zero to the velocity of its collision time is what lets the same chain rule answer a new question.

**12-13 January 2026: measuring displacement.** The [zero-stability study](https://github.com/Martin123132/Motion-TimeSpace-/blob/53f9fe2fe502746415d6e0d71601b95b21748e3e/Zero%20Stability%20of%20the%20Riemann%20%CE%BE%E2%80%93Function%20Under%20Admissible%20Smoothing%20Operators%20A%20Numerical%20Elimination%20Study#L72-L104) distinguishes multiplication by a nonvanishing weight, which fixes zeros automatically, from Gaussian convolution, where the numerical tests showed drift. The [displacement summary](https://github.com/Martin123132/Motion-TimeSpace-/blob/a949feaaa40ecfc9eb711a5a2f0b6e607afd0e99/CONSOLIDATED%20SUMMARY%20%CF%83%E2%80%93RG%20DYNAMICS%20OF%20RIEMANN%20ZEROS#L9-L44) and [renormalization-flow note](https://github.com/Martin123132/Motion-TimeSpace-/blob/2653279e56a37c8e898c2a07813c05b7b1a64d78/Renormalization-Flow%20Geometry%20of%20Riemann%20Zeta%20Zeros#L20-L55) track zero positions across smoothing scales and study perturbations. Smoothing the Riemann-Siegel $Z$ function and smoothing $\xi$ need not give the same motion: multiplying a signal by a nonconstant weight does not in general commute with convolution. No empirical dimension or invariance claim is assumed here.

**Why the archive looks newer.** The [3 May 2026 reorganisation](https://github.com/Martin123132/Motion-TimeSpace-/commit/f604b7e01f0af1efe855534da798a6c49e32e681) renamed the files by research area. The [3 June 2026 move](https://github.com/Martin123132/Motion-TimeSpace-/commit/a81979c02ae8b6f69c827ccee057b82fe690268e) put those files into the legacy archive. The Git file identifiers for the six November and January records (using the 8 November version of the first note) match across both moves.

## The dedicated heat-flow repository in 2026

**14 January: tracking motion in the new repository.** [Part 1, lines 1-23](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/1be186bff9b481de1278419b838ce18b92664113/part%201#L1-L23) records experiments on finite windows of the Riemann xi signal. The project compared zeros before and after Gaussian smoothing and noted that a displacement statistic could become meaningless when zero counts changed. These were experiments, not a proof about the whole heat flow.

**11 July: resolving a multiple zero.** The [positive-boundary note, lines 55-75](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/a78d6926d894efbc4de403399feb5dde0aca4c58/outputs/jensen_window_pf_newman_positive_boundary_attainment_lemma.md#L55-L75) records the local Hermite splitting and the resulting inverse-square cluster energy, for arbitrary multiplicity. It appears in [merged pull request 3](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/pull/3). In the Newman time increment $\tau$, the leading cluster positions are $c+\sqrt{2\tau}\,\lambda_i$. For the classical local splitting result see [D. H. J. Polymath, Proposition 3.1(ii)](https://arxiv.org/pdf/1904.12438#page=12).

**1 August: the discriminant of one cluster.** The [first-jet winding note, lines 15-29](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/16e17f533b59ada6ec8fd331e37756e8b27fb3ac/outputs/jensen_window_pf_newman_first_jet_winding_gate.md#L15-L29) is dated 26 July internally and appears in [merged pull request 6](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/pull/6). It evaluates the exact squared difference product for the model with one initial zero of multiplicity $m$:

$$
\operatorname{disc}_x(e^{-\tau\partial_x^2}x^m)
=(2\tau)^{\binom m2}\prod_{j=1}^m j^j .
$$

The Hermite discriminant itself is classical; compare [DLMF 18.16.21](https://dlmf.nist.gov/18.16.E21) after passing to the monic probabilists' convention. This calculation concerns one cluster. The winding index in that note and the discriminant order count different things.

**13 August: the polynomial used in this paper.** The [secondary cubic note, lines 7-46](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_secondary_cubic_layer_gate.md#L7-L46) is dated 3 August internally. The Git commit and [merged pull request 7](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/pull/7) are dated 13 August. After the quadratic contributions cancel, the note records the model

$$
P_m(y,q)=\exp(q\partial_y^2+\partial_y^3/12)y^m
$$

and the $N^{-4/3}$ collision correction, writing $D$ for the Jensen degree $N$. This is exactly $P_m$ in equation (1) of the present paper, after renaming $y$ to $x$. The [next calculation](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_tertiary_universal_layer_gate.md#L9-L19) explains why there is no independent fourth derivative at the indicated order of that Jensen expansion. The present paper deliberately adds a fourth derivative as a separate perturbation; it does not reinterpret that cancellation as a quartic term.

**December: two different extensions.** [Revision 3 of the Jensen paper](https://github.com/Martin123132/cubic-jensen-collisions/blob/f3a0c3adadf27f4fb5eed52706daf1f54ad8477d/paper/Cubic-Jensen-collisions-v3.tex) supplies the uniform estimate and collision analysis for the finite-degree transition. Its [provenance record](https://github.com/Martin123132/cubic-jensen-collisions/blob/f3a0c3adadf27f4fb5eed52706daf1f54ad8477d/PROVENANCE.md) distinguishes the August notes from those proofs. The present paper asks a different question about the model itself. At a fixed starting heat $v$, two locations $a$ and $a'$ acquire different heat velocities, with difference $4(a-a')$. This is the mechanism behind Theorem A. Theorems B and C address a triple spatial contact and the full discriminant coefficient.

## Why the paper also cites Koide and Schubr

The earlier project calculation is the one-cluster instance of the more general comparison in Section 1. To compare conventions set $u=2\tau=-2h$. For a polynomial with distinct initial centres $\alpha_i$ and multiplicities $m_i$, the different clusters contribute not only the individual Hermite discriminants but the cross factor

$$
\prod_{i<j}(\alpha_i-\alpha_j)^{2m_i m_j}.
$$

This factor is nonzero. All within-cluster orders therefore add. [Akihiro Koide, version 1, Section 2.2, p. 4](https://doi.org/10.6084/m9.figshare.35231329.v1) and [Scott Schubr, edition 1, Lemma 3.1](https://research.luminaryoddities.org/LO-2026-0467/v/1/files/Hermite_Collision_Classification.pdf#page=5) give the general formula for complex monic polynomials. That is the result applied in equation (5) and at the start of Section 3. The earlier single-cluster calculation and the later general statement deserve their respective credits.

The dates identify particular records, not the first discovery of the underlying mathematics. No theorem here assumes the Riemann hypothesis, and no access to private research files is needed to verify this paper.
