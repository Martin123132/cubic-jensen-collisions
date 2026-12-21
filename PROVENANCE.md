# Research provenance

The [project chronology](quartic-separation/PROVENANCE.md) traces Martin Ollett's zero-motion question from November 2025 through the January numerical experiments and the July and August calculations. The [attribution note for all six papers](ATTRIBUTION.md) separates the history of the derivations from the sources cited in the final manuscripts.

## August 2026

Martin Ollett's heat-flow project records the cubic coefficient $1/12$, the $D^{-4/3}$ correction and the exact degree-three example at [commit ddefc5c910ac388c143274afb56daa6ce01489e9](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/commit/ddefc5c910ac388c143274afb56daa6ce01489e9). The secondary note bears an internal date of 3 August; the Git commit is dated 13 August. Neither establishes the date of first public disclosure.

- [Cubic scaling and first local collision law](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_secondary_cubic_layer_gate.md)
- [Conditional next correction](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_tertiary_universal_layer_gate.md)
- [Long-form derivation, section 11.197](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/formal_core.md#L45616-L45862)
- [Original source checksums and comparison record](provenance/source_pins.json)

The historical comparison record is a snapshot, not an instruction to fetch a different checkout. Its complete formal core changed after the referenced commit; the named section matched after line-ending normalization. The original scripts and broader RH project are not dependencies of the verification here.

## December 2026

The December review adds a uniform contour estimate for exponential-type input, a proof ordering the real contacts, a sharp first-contact bound, and transfer to the finite polynomial on bounded scaled intervals for sufficiently large degree. Revision 3 changes authorship and method disclosures relative to revision 2, not the mathematical arguments.

Revision 3 derives the Appell equation from the generating function and includes its own proof of the known zero-heat count. It identifies the classical three-variable Hermite family and Douak's equation. The matches with Hanan's identity and the Meixner generating function were identified during review of the project's argument. The [11 August Jensen clock record](https://github.com/teal-sea/zeta-lab/commit/3c97860a5d1bafbccff6c534b17475e0d97e39c5) concerns the leading scale. See [attribution for paper 1](ATTRIBUTION.md#1-finite-jensen-limits) and sections 8–10 of the paper for the comparisons. No claim of worldwide priority or completed external review is made.

## File integrity

The nine revision 3 files were checked against `Cubic-Jensen-referee-v3.zip` (SHA-256 `7cb75de646a38729768efec9f39103b2708583107feb354929a785ddb1dc41ab`). Its PDF, TeX and brief are in `paper/`; the three scripts and results are in `verification/` and `results/`.

The earlier `cubic-referee-packet.zip` (SHA-256 `60d3008c335fb5e5f99c6e1b5e6161ccf41242c0bcf6dae38798aaea6d140cda`) supplies the supplemental exact-algebra and cosine programs, their two records, and the historical source pins. The original archives are not required or mirrored.

[SHA256SUMS](SHA256SUMS) covers these 14 imported files. It detects accidental changes relative to this snapshot; it is not a digital signature. Keep the imported files intact when testing. The project-level runner, workflow and documentation are maintained separately.

## Companion paper, 18 December 2026

[Draft 1.1](companion/) is a separate paper, not a revision of the Jensen manuscript. It makes the initial quartic root counts explicit in Appendix A. The [companion manifest](companion/SHA256SUMS) covers its 20 payloads. Its SHA-256 is `485f0376c89e1be2cccd0a446a340f8b74567210d5c89c4cc01123909d25b4c5`.

All 21 files are preserved from the draft 1.1 review archive (archive SHA-256 `7d2d5e4716b11bfb579577868f539496438337d547c609745c5c0bbd784b7894`). The archive itself is not needed. [Verification and provenance](companion/README.md) identify the two earlier sets of checks.
