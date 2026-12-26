# Contributions and responsibility

Martin Ollett is the author of all thirteen papers. He started the [zero-motion investigation in 2025](quartic-separation/PROVENANCE.md), directed the calculations and chose which questions to pursue. The [August 2026 project notes](PROVENANCE.md#august-2026) already give the cubic model and the first correction used in Part I. The roles below describe how the manuscripts, arguments and checks were produced. The records for [papers 1–6](ATTRIBUTION.md), [paper 7](eventual-squarefreeness/PROVENANCE.md), [paper 8](all-degree-squarefreeness/PROVENANCE.md), [paper 9](recovery-thresholds/PROVENANCE.md), [paper 10](sextic-recovery/PROVENANCE.md), [paper 11](sextic-stability/PROVENANCE.md), [paper 12](sextic-timing/PROVENANCE.md) and [paper 13](sextic-root-positions/PROVENANCE.md) distinguish sources used in the proofs from equivalent results identified in review.

## Cubic Jensen limits, Revision 3

**Martin Ollett** selected the August scaling for further study. He is responsible for verifying the mathematics, references and final manuscript before submission.

**OpenAI Codex** contributed to the mathematics, including the uniform contour estimate (6), the boundary argument ordering the rightmost pair, and the sharp bound (10). Codex drafted the manuscript, wrote and ran the verification programs, and prepared this repository.

**ChatGPT** assisted with mathematical checks. **Dot** subsequently identified the boundary identity in Hanan and the kernel as a Meixner generating function. Revision 3 names both precedents. These AI-assisted checks are not external human peer review. Exact model versions were not recorded for all contributions.

The [paper](paper/Cubic-Jensen-collisions-v3.pdf) identifies the roles on page 1 and the computational methods on page 10. The [historical record](PROVENANCE.md) separates project chronology from claims of priority.

## Sharp curvature, companion draft 1.1

**Martin Ollett** initiated and directed the research and is the human author responsible for the claims. **OpenAI Codex** developed the continuous-degree argument, curvature bounds and Appendix A example, implemented the verification programs and drafted the manuscript. **ChatGPT** and **Dot** assisted with checks and literature comparisons. These are AI-assisted checks, not independent human peer review. See [page 15 of the companion](companion/convexity.pdf#page=15) for the full statement.

## Cubic Appell powers, RC2

**Martin Ollett** directed the research and is the human author responsible for the claims. **OpenAI Codex** contributed mathematical arguments, drafting, Lean formalization and exact controls. **Dot** assisted with review and verification. These AI-assisted checks are not independent human peer review. See [page 8 of the paper](appell-powers/Cubic-Appell-Powers.pdf#page=8) and the [formal statement map](appell-powers/FORMAL-SCOPE.md).

## Contact packing, RC1

**Martin Ollett** initiated and directed the investigation and is the human author responsible for the claims. AI-assisted review supplied the initial full-packing obstruction and quintic example. **OpenAI Codex** developed the stronger bounds, formalized the proof in Lean, wrote the computations and drafted the paper. **ChatGPT** and **Dot** assisted with mathematical checks. This is not independent human peer review. See [page 6 of the paper](contact-packing/Packing-double-roots.pdf#page=6) and the [proof map](contact-packing/formal/PROOF.md).

## Quartic separation, RC4

**Martin Ollett** initiated and directed the investigation and is the human author responsible for the claims. **OpenAI Codex** contributed to the proofs, Lean formalization, computations and drafting. **ChatGPT** and **Dot** assisted with mathematical review and checks of the arguments. These AI-assisted checks are not independent human peer review. See [page 8 of the paper](quartic-separation/Quartic-separation.pdf#page=8), the [formal proof map](quartic-separation/FORMAL-SCOPE.md) and the [research chronology](quartic-separation/PROVENANCE.md).

## Cubic trace precision, RC1

**Martin Ollett** initiated and directed the research and is the human author responsible for the claims. **OpenAI Codex** contributed mathematical arguments, Lean proofs, computations and writing. Additional AI-assisted checks covered the power construction in Section 1. These checks are not independent human peer review. See [page 7 of the paper](wild-cubic-traces/Cubic-trace-precision.pdf#page=7) and the [formal proof map](wild-cubic-traces/FORMAL-SCOPE.md).

## Eventual squarefreeness, RC1

**Martin Ollett** initiated and directed the investigation and is the human author responsible for the claims. **OpenAI Codex** developed the argument, computations and manuscript with him. AI-assisted review checked the proof, research chronology and arithmetic tests. This is not external human peer review. The [written proofs](eventual-squarefreeness/paper-seven.pdf) and [finite verification suites](eventual-squarefreeness/README.md) are distinct from the Lean proofs for earlier papers.

## Squarefreeness in all degrees, RC2

**Martin Ollett** initiated and directed the programme, set the questions and is the human author responsible for the claims. **OpenAI Codex** contributed to the local estimates, product-formula argument and finite descent, developed Lean proofs, implemented the arithmetic checks and helped draft the manuscript. **ChatGPT** and **Dot** assisted with review of the arguments, formal statements and computations. These checks are not human peer review or an independent second run of all 55 compiled decisions. See [Appendix E and reference AI](all-degree-squarefreeness/paper-eight.pdf#page=33), [provenance](all-degree-squarefreeness/PROVENANCE.md) and the [verification boundary](all-degree-squarefreeness/README.md#what-is-checked-where).

## Two recovery thresholds, RC2

**Martin Ollett** directed the research, pursued the inverse problem and set the verification criteria. **OpenAI Codex** contributed mathematical derivations, proof development, Lean formalisation, computational tests and drafting. **Dot** reviewed the precursor proofs and RC1. These AI-assisted checks are not human peer review. See [Section 11 and reference AI](recovery-thresholds/paper-nine.pdf#page=11), the [research history](recovery-thresholds/PROVENANCE.md) and the [formal scope](recovery-thresholds/paper-nine.pdf#page=10).

## Sharp global recovery of sextics, RC1

**Martin Ollett** directed the programme, set the global recovery question and required explicit sharpness witnesses. **OpenAI Codex** contributed the derivations, elimination certificates, Lean proofs, computations and drafting. **Dot** supplied the fixed heat shift and seven-point sign test during review, replayed the formal proof and reviewed the manuscript. These are AI-assisted checks, not human peer review. See [Section 9 and reference AI](sextic-recovery/paper-ten.pdf#page=9), the [research history](sextic-recovery/PROVENANCE.md) and the [formal scope](sextic-recovery/paper-ten.pdf#page=8).

## The sharp stability jump for sextic heat records, RC1

**Martin Ollett** directed the programme and set the sharp stability question. **OpenAI Codex** contributed mathematical derivations, exact computations, Lean formalisation, verification tools and drafting. **Dot** reviewed the written proof, replayed the formalisation and checked the manuscript and its attribution. These AI-assisted checks are not human peer review. [Section 11](sextic-stability/paper-eleven.pdf#page=11) and the [research history](sextic-stability/PROVENANCE.md) distinguish the construction adapted from Jin from the earlier witness and the uniform estimates. See also the [formal scope](sextic-stability/paper-eleven.pdf#page=10).

## Sharp Lipschitz recovery of sextics from unlabelled collision times, RC2

**Martin Ollett** directed the research and selected the timing problem. **OpenAI Codex** contributed mathematical arguments, Lean proofs, exact calculations, verification tools and drafting. **Dot** reviewed the component proofs and the RC1 manuscript. These AI-assisted checks are not human peer review. RC2 adds the [comparison with Jin's fixed Hermite reference](sextic-timing/paper-twelve.pdf#page=9). See [verification and attribution](sextic-timing/paper-twelve.pdf#page=10) and the [research history](sextic-timing/PROVENANCE.md).

## Sharp two-way stability for sextic roots and collision times, RC1

**Martin Ollett** directed the research and selected the root-position problem. **OpenAI Codex** contributed mathematical arguments, Lean proofs, exact computations, verification tools and drafting. **Dot** reviewed the component proofs and the RC1 manuscript, reusing the completed Lean replays for the unchanged sources. These AI-assisted checks are not human peer review. The [research history](sextic-root-positions/PROVENANCE.md) distinguishes the inputs to the proofs from equivalent formulas found during comparison. See also [verification and calibration](sextic-root-positions/paper-thirteen.pdf#page=11).
