# Attribution and related results

The [reading editions](editions/) incorporate these clarifications in the papers themselves. The linked base versions below preserve the wording that was reviewed.

**Martin Ollett, papers 1–6.** This note clarifies the wording in the [six archived drafts](https://github.com/Martin123132/cubic-jensen-collisions/tree/914d374d52a38263b7a6105e30c99f7a656ec23a). The [contribution statement](CONTRIBUTIONS.md) records the work of the author and the AI tools. The [research chronology](quartic-separation/PROVENANCE.md) gives the underlying records.

Three questions matter here: **What did the project derive? What did the proof use? Where else does the result occur?** A reference added during revision may justify a step the project had already proved. Dates identify versions. Neither a date nor a mathematical match establishes who read or influenced whom, in either direction.

## 1. Finite Jensen limits

**Project record.** Martin Ollett's [November 2025 zero-motion question](https://github.com/Martin123132/Motion-TimeSpace-/commit/308abd8a20f974c84f510b402efef960773b5499) led to [January experiments with Gaussian smoothing](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/1be186bff9b481de1278419b838ce18b92664113/part%201#L1-L23). The mathematical link to these papers becomes explicit in the [July Hermite calculation](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/pull/3) and the [single-cluster discriminant](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/pull/6), dated 26 July and committed 1 August.

The [cubic-layer note](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_secondary_cubic_layer_gate.md#L7-L40), dated 3 August and committed 13 August, already contains both

$$
P_m(y,q)=\exp(q\partial_y^2+\partial_y^3/12)y^m
\quad\text{and the time correction}\quad
\frac{\rho q_m}{4}D^{-4/3}.
$$

Here $q_m$ is the first collision heat. The [next note](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_tertiary_universal_layer_gate.md) studies the next correction conditionally. [Revision 3](paper/Cubic-Jensen-collisions-v3.pdf) supplies the uniform finite-transform estimate, the order of real collisions and its transfer to the finite cluster. The August calculation and the December proof are distinct stages of the same project.

**Sources used and matches found in review.** Section 2 uses [Pólya inversion, Theorem 3.1](https://arxiv.org/abs/1907.02617). The project had the boundary calculation and rightmost-pair argument before the literature review identified [Hanan's identity, (2.2)](https://msp.org/pjm/1961/11-3/pjm-v11-n3-p12-p.pdf#page=5). The words “using Hanan's identity” on page 1 describe the identity in the final proof, not how the argument was found. Section 4 uses the sign change and the boundary value at infinity to order the collisions. The [Meixner generating function](https://dlmf.nist.gov/18.23.E4) was likewise identified in review. Section 9 gives the substitution.

**Related results.** [Raza et al., (12)](https://doi.org/10.1186/s13662-020-03102-0) give the polynomial family. The [August numerical clock](https://github.com/teal-sea/zeta-lab/commit/3c97860a5d1bafbccff6c534b17475e0d97e39c5) concerns the leading $D^{-1}$ scale. Section 8 compares [the December quadratic estimate, (28)](https://hexagonmath.org/pdf/2611.00996v3#page=33) at the cancellation point: its stated error does not resolve the cubic correction already recorded in August.

## 2. Sharp curvature

**Project result.** The [companion](companion/convexity.pdf) varies the degree of the August polynomial. Theorem 1 locates the unique minimum and maximum of the scaled second difference of the cubed first-collision parameter at degrees **4 and 13**. Corollary 2 deduces the optimal shift for every starting degree. The proof uses the boundary identity for orientation and certifies the second differences separately. Ordering first collisions does not order their increments, as Appendix A demonstrates.

**Related results.** [Arizmendi and Perales, (3.1) and the proof of Proposition 6.8](https://arxiv.org/pdf/1611.06598#page=17) consider the same signed third-cumulant perturbation of Hermite. For the companion's symbol $S(z)=\exp(-z^2/(2n)-\lambda z^3/(3n^2))$, the finite transform is $-n^{-1}\partial_z\log S(nz)=z+\lambda z^2$ through the relevant degree. This identifies the family. Proposition 6.6 concerns eventual real-rootedness of powers, a different comparison from the curvature across degrees. The companion also compares Eriksson's ordering under differentiation and the limiting endpoint of Chistyakov and Götze; neither comparison supplies its second-difference bounds.

## 3. Real-time collisions

**Motivation and proof.** [Borcea and Shapiro, Problem 7.4(c)](https://www.researchgate.net/publication/405271422_FINITE_HERMITE-POULAIN_SEMIGROUPS_AND_FINITE_FREE_ADDITIVE_CONVOLUTION) motivated the application to formal powers. The project used Arizmendi and Perales' finite-cumulant convention to identify the family. [Sections 1–4](appell-powers/Cubic-Appell-Powers.pdf) show that at a multiple root the derivative of order $n$ vanishes for **every** choice of initial data of the dual equation. The Airy proof uses the [Airy zero theorem](https://dlmf.nist.gov/9.9#i) and Hadamard factorization. The [Lean proof](appell-powers/FORMAL-SCOPE.md) uses a Hermite-polynomial argument. The real ordering comes from paper 1.

**Airy comparison.** The project screened Koide's theorem statements during the curvature search. The specific match with [Koide, §§6.2–6.3](https://doi.org/10.6084/m9.figshare.35231329.v1) was documented in the later comparison of the six drafts. Koide proves the real-zero property for the shifted Airy derivatives at real $w$ and gives the corresponding recurrence and matrix. To check the overlap, put $\alpha=-\sqrt[3]{4}$, $w=-\alpha^2q$ and $\xi=w^2+\alpha z$. For the seed $f$ in (5) and Koide's matrix $T_n$,

$$
f^{(n)}(z)=\alpha^n e^{4qz}(\partial_\xi+w)^n\operatorname{Ai}(\xi),
\qquad
\det(\xi I-T_n(w))=\alpha^nP_n(z,q).
$$

The first identity follows by differentiation and the second by expanding the band determinant and comparing with (1). Koide considers a multiple zero of a shifted Airy derivative. Paper 3 starts from a multiple root of the **characteristic polynomial** and proves the all-initial-data criterion, then counts the real events. The comparison identifies the same Airy step, not the source of the project's duality argument.

Once only one double root remains, the simple heat order also follows from the [general formula discussed under paper 5](#5-quartic-separation). Section 4 derives it directly by splitting the pair.

## 4. Contact packing

**Project result.** An AI-assisted check in this project produced the initial obstruction to filling every double-root slot and the quintic example. [Sections 1–3](contact-packing/Packing-double-roots.pdf) develop two polynomial divisibility arguments. For $n\ge4$ in characteristic zero or $p>n$ they give $8K\le3n+2$, strengthened to $8K\le3n$ at zero heat. The paper proves both directions of the full-packing classification: $n=5$, characteristic $53$, $q^3=-1$.

**What the comparisons establish.** The proof differentiates its polynomial boundary expression directly. The comparison to Hanan in §1 explains its characteristic-zero form. [Loureiro and Van Assche, Proposition 2.2 and (3.45)](https://arxiv.org/pdf/1901.01121v2#page=9), citing Ben Romdhane, give the root count used in the discussion of zero heat in characteristic zero. That discussion is separate from the [proof of Theorem A](contact-packing/formal/PROOF.md) at arbitrary heat. Douak's classification identifies the family; it is not the packing argument.

## 5. Quartic separation

**Derivation and presentation.** The project's [single-cluster calculation](quartic-separation/PROVENANCE.md) precedes the December work. The project later proved the two special cases needed here: the order at a heat with double contacts and the inner order at a triple contact. These [direct Lean proofs](quartic-separation/FORMAL-SCOPE.md) were in place before the comparison with Schubr's Lemma 3.1 for this paper. The comparison with Koide's §2.2 was added during manuscript review.

**What RC4 cites.** [Koide, §2.2, p. 4](https://doi.org/10.6084/m9.figshare.35231329.v1) and [Schubr, Lemma 3.1](https://research.luminaryoddities.org/LO-2026-0467/v/1/files/Hermite_Collision_Classification.pdf#page=5) give the general heat order $\sum_i\binom{m_i}{2}$ for distinct spatial centres of multiplicities $m_i$. [RC4](quartic-separation/Quartic-separation.pdf#page=2) cites and applies that formula with $u=-2h$ in (5) and at the start of §3. Section 1 also gives the local derivation. The earlier one-cluster calculation is not a claim to the general formula.

**What changes when the quartic coefficient moves.** Theorem A varies $r$, not just heat. The project obtains $q'_a(0)=4a-64v^2$ at a double root $a$ over heat $v$. Thus the prescribed perturbation distinguishes two locations at the same heat. Theorem B fixes the signed constant at an isolated triple root; [Kuijper and Florack, §3.1.2](https://webdoc.sub.gwdg.de/ebook/serien/ah/UU-CS/2001-23.pdf#page=14) give the related classical cusp model. Theorem C computes the leading term with the moving residual, including the case where its discriminant vanishes at the base point. The heat-order citations concern the count at fixed $r$, not the derivation of these variations in $r$.

## 6. Cubic trace precision

**Project result.** [Paper 6](wild-cubic-traces/Cubic-trace-precision.pdf) asks how many digits of the unscaled cubic trace identify the field under a single change of integral basis. Theorems A and B give the four precision ranges, the intermediate cube-class test, the threshold $2t+2$ and a common substitution for the middle digits. The sharp exponent claims concern the specified power construction.

**Clarification to pp. 2–3.** The project had already obtained the regrouping $g(x)g(y)=g(1)g(xy)$ by comparing $(x,y,z)$ with $(xy,1,z)$ when review identified [Shapiro and O'Ryan, Lemmas 12 and 14](https://doi.org/10.1016/j.jpaa.2013.03.005). The phrase “follows the regrouping” means the same argument occurs in their field setting. It does not describe how this project arrived at it. Section 2.2 gives the argument on potentially nonfree quotients; the substitution must work on the original modules.

**Field labels versus trace precision.** The degree-$p$ representatives are in Amano's classification, as tabulated by [Yokoyama and Yoshida, Proposition 1.8](https://arxiv.org/pdf/1105.5520v2#page=3). A later comparison gives another route to the field labels for $e=p^t$: apply [Awtrey et al., Theorem 2.5](https://www.arieluy.com/assets/pdfs/Discriminants_Paper.pdf#page=4) to distinguish different residues via the leading discriminant digit, and [Lee and Lee, Theorem 3.3](https://arxiv.org/pdf/2610.08395#page=15) to lift sufficiently long truncations for equal residues. Section 3 instead uses a direct valuation argument and Hensel's lemma. Determining which fields are isomorphic is a different question from determining which reduced cubic forms still agree.
