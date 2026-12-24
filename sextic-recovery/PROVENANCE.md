# Research record and attribution

**Paper ten, RC1, 24 December 2026.** Martin Ollett, *Sharp global recovery of sextics from heat collisions*.

The direction of the research changed from predicting collisions to recovering the polynomial that produced them. [Paper nine](https://github.com/Martin123132/cubic-jensen-collisions/blob/22e8368118e92200a54935a70f995b7c4f926475/recovery-thresholds/paper-nine.pdf) treats recognition of a specified source and separation in a neighbourhood. Paper ten compares every pair of centred monic sextics. At degree six those earlier prefix lengths are 6 and 9. They are not the all-pairs lengths 10 and 12.

The chronology below follows [the public research record for paper nine](https://github.com/Martin123132/cubic-jensen-collisions/blob/22e8368118e92200a54935a70f995b7c4f926475/recovery-thresholds/PROVENANCE.md). The dates document the development of the problem, not the first proof of the sextic result or another author's dependence on it.

## The route to this polynomial

| Date of record | Evidence and scope |
|---|---|
| November 2025 | [7 November flow proposal](https://github.com/Martin123132/Motion-TimeSpace-/blob/38379798ac81a65fc0b99c17084fe7dfbabdb38f/The%20Riemann%20%CE%B6%E2%80%93Function) and [29 November, §2.3(b)](https://github.com/Martin123132/Motion-TimeSpace-/blob/308abd8a20f974c84f510b402efef960773b5499/THE%20RIEMANN%20HYPOTHESIS%20AS%20A%20GEOMETRIC%20INVARIANCE%20PRINCIPLE#L110-L122). The question of moving zeros was explicit. The implicit velocity formula requires a simple root. The proposed planar Laplacian is not the one-dimensional heat operator of this paper. |
| January 2026 | [12 January study](https://github.com/Martin123132/Motion-TimeSpace-/blob/53f9fe2fe502746415d6e0d71601b95b21748e3e/Zero%20Stability%20of%20the%20Riemann%20%CE%BE%E2%80%93Function%20Under%20Admissible%20Smoothing%20Operators%20A%20Numerical%20Elimination%20Study), [13 January geometry](https://github.com/Martin123132/Motion-TimeSpace-/blob/2653279e56a37c8e898c2a07813c05b7b1a64d78/Renormalization-Flow%20Geometry%20of%20Riemann%20Zeta%20Zeros) and [14 January experiments](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/1be186bff9b481de1278419b838ce18b92664113/part%201). The project compared multiplication with convolution, tracked shifts and tested a semigroup. These are numerical investigations, not a proof of invariance or a claim to have introduced Gaussian heat flow. |
| 11 July 2026 | [Hermite cluster splitting](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/a78d6926d894efbc4de403399feb5dde0aca4c58/outputs/jensen_window_pf_newman_positive_boundary_attainment_lemma.md#L55-L75) and the [double-zero calculation](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/a78d6926d894efbc4de403399feb5dde0aca4c58/outputs/jensen_window_pf_scaled_double_zero_boundary_layer_lemma.md#L42-L66). For fixed shift, the latter gives the leading time displacement $\rho/(8D)$ and an external-field correction at order $D^{-2}$. This is the double-root case. |
| Note dated 26 July, committed 1 August | [Single-cluster discriminant and orientation](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/16e17f533b59ada6ec8fd331e37756e8b27fb3ac/outputs/jensen_window_pf_newman_first_jet_winding_gate.md#L16-L32). It computes $(2\tau)^{\binom{m}{2}}\prod_{i=1}^m i^i$ for one Hermite cluster. This is not a claim to the general multi-centre formula. |
| Notes dated 3 August, committed 13 August | [Leading arbitrary-multiplicity layer](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_jensen_boundary_layer_gate.md#L9-L41) and [secondary cubic layer](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_secondary_cubic_layer_gate.md#L7-L46). Cancellation of the leading quadratic term leads to the $D^{-4/3}$ time correction at multiplicity at least three and the fixed cubic Appell model. The later uniform finite approximation is a separate step. |

The six early Motion-TimeSpace records identified in the [existing public chronology](https://github.com/Martin123132/cubic-jensen-collisions/blob/30bb07b7e71f888004a5e471fd118966c6e6dbe1/quartic-separation/PROVENANCE.md) retain the same Git blob identities through the May and June reorganizations. The first surviving text is the 8 November revision of the 7 November proposal. The archive moves are not the start dates.

## Input, motivation and comparison

- **Used:** the logarithmic centres and sign-change approach of Ollett, paper nine, especially Sections 2, 4 and 9. The sextic repairs there concern shorter prefixes. Here two integer identities eliminate the first two nontrivial switches; the last switch gives the complete exceptional family.
- **Used:** Seokho Jin, [triangular quadratic reconstruction](https://hexagonmath.org/pdf/2612.05909v1#page=10), Theorems 3.1 and 3.3, and [Remark 3.4](https://hexagonmath.org/pdf/2612.05909v1#page=14). This was consulted during the work. It motivates the branch comparison. The formal proof verifies the specific sextic rows directly.
- **Comparison:** Jin's [Theorem 5.15](https://hexagonmath.org/pdf/2612.05909v1#page=30) concerns stability along a parametrised pair. High order in the parameter need not mean exact equality of the first eleven coefficients. No inference about authorship or exclusive priority follows from this comparison.
- **Motivation:** [paper eight](https://github.com/Martin123132/cubic-jensen-collisions/blob/22e8368118e92200a54935a70f995b7c4f926475/all-degree-squarefreeness/paper-eight.pdf) motivated testing the restriction to simple time records. The homogeneous Bezout certificate in this packet proves the claim for the exceptional sextics independently. None of the earlier native decisions is imported.

## Authorship and review

Martin Ollett directed the programme, posed the recovery and sharpness questions and set the verification criteria. OpenAI Codex contributed mathematical derivations, certificate generation, the formal proof, computation and writing. AI tool versions were not consistently recorded. A separate AI-assisted review of the written argument supplied the explicit shift of -100 and its seven-point sign test. The formal proof checks those signs for the full stated parameter box.

The S2 formal packet received a separate AI-assisted replay, reported by the author: 22 sources, 116 axiom reports, 960 rational resultant comparisons and 25 scaled and shifted exceptional differences. The latter comparisons are review observations, not bundled tests or proof hypotheses. This is not independent human peer review. RC1 is a new manuscript based on the two reviewed inputs; the reviews were not of the finished RC1 text.

## Integrity

The starting proof and the formalisation were separately frozen before assembling RC1.

| Input | SHA-256 of original ZIP |
|---|---|
| S1 | `ae49c79b9a498614ac7c34cef44484f3eaf415ce1ba2e351807c055b5a0739c7` |
| S2 | `5cceee2d1548be65efe9ee4be0945b42e7bdedb941ecf1ecf056459ea7f24fea` |

The entire S2 payload is preserved byte for byte under `formal/`. Only the exact verifier and integer identities from S1 are copied into `checks/`, along with a fresh transcript. The original archives are not needed to reproduce the checks.
