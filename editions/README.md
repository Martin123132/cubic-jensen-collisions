# Attribution edition 1

**Martin Ollett · 21 December 2026**

These six reading editions distinguish the author's research record, the sources used in each proof and the parallels identified in later reviews. The [attribution note](../ATTRIBUTION.md) gives the comparisons in one place. Each PDF links to its section of that note from the footer.

| Reading edition | Where to look | Reviewed text |
| --- | --- | --- |
| 1. [Cubic Jensen limits](01-jensen.pdf) · [TeX](01-jensen.tex) | pp. 1, 4, 8–10: the August correction, the December estimate and the later identification of the Hanan and Meixner formulas | [Revision 3](../paper/Cubic-Jensen-collisions-v3.pdf) |
| 2. [Sharp curvature](02-curvature.pdf) · [TeX](02-curvature.tex) | pp. 3–4, 15: the signed third-cumulant family and the distinct problem of curvature in degree | [Draft 1.1](../companion/convexity.pdf) |
| 3. [Cubic Appell powers](03-appell-powers.pdf) · [TeX](03-appell-powers.tex) | pp. 1–2, 4–5, 8: the motivation for the power family and the comparison of shifted Airy derivatives with repeated eigenvalues | [RC2](../appell-powers/Cubic-Appell-Powers.pdf) |
| 4. [Contact packing](04-packing.pdf) · [TeX](04-packing.tex) | pp. 1–2, 5–6: direct divisibility arguments versus the characteristic-zero count at zero heat | [RC1](../contact-packing/Packing-double-roots.pdf) |
| 5. [Quartic separation](05-quartic-separation.pdf) · [TeX](05-quartic-separation.tex) | pp. 2, 4–5, 8: general heat order at fixed quartic coefficient, direct proofs of the special cases and the effect of varying that coefficient | [RC4](../quartic-separation/Quartic-separation.pdf) |
| 6. [Cubic trace precision](06-cubic-traces.pdf) · [TeX](06-cubic-traces.tex) | pp. 2–4: the project calculation, the matching regrouping over fields and another way to identify field labels | [RC1](../wild-cubic-traces/Cubic-trace-precision.pdf) |

The page numbers and numbered statements match the base versions. The comparison in paper 3 includes an additional unnumbered display. These are editorial editions, not new proof releases or claims of a new review. Cite the paper title and base version with “Attribution edition 1, 21 December 2026” when referring to this wording.

## Build and verify

Each TeX file is self-contained. Paper 2 includes the original plot source inline; paper 3 includes the original proof supplement inline. To build a copy, run this from the repository root with Tectonic and an existing output directory:

```sh
tectonic editions/01-jensen.tex --outdir <output-directory>
```

[SHA256SUMS](SHA256SUMS) covers just these six TeX files and their PDFs. From this directory, run `sha256sum -c SHA256SUMS` to check the distributed files. A local typeset may have different PDF metadata. The [original verification packages](../README.md) retain their own manifests, Lean sources and replay instructions.
