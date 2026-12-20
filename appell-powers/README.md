# No nonreal collisions at real times for cubic Appell powers

Martin Ollett · RC2 · 20 December 2026 · Research draft for independent review

## Read the paper

**[Read the eight-page paper](Cubic-Appell-Powers.pdf)** · [TeX](manuscript.tex) · [Supplement](proof-supplement.tex) · [Formal statement map](FORMAL-SCOPE.md)

The paper concerns real heat and nonzero real power time. It proves that nonreal roots are simple in these regimes, counts real collision events, and identifies the emerging pair and its signed square-gap law. The power-time origin is handled separately in Section 5.

Martin Ollett directed the research. OpenAI Codex contributed mathematical arguments, drafting, Lean formalization and exact checks. The formalization verifies the listed mathematical statements, not every proof route in the text. This is not a report of independent human peer review.

`manuscript.tex` and `proof-supplement.tex` together give the paper, including the fixed-disk splitting theorem, the universal coefficient, and a self-contained proof of the real collision census. From this directory, compile with `latexmk -pdf manuscript.tex` or run `pdflatex manuscript.tex` twice. The source uses standard TeX Live packages (Latin Modern, AMS math, booktabs, xcolor, fancyhdr, geometry and hyperref).

## Replay the formal statements

The Lean proof is a source rebuild. The bundle does not contain the Lean compiler or prebuilt dependency files. Use Lean 4.34.0-rc2, Python 3.10 or newer, Git, and trusted prebuilt Mathlib at commit `85e3a25e006c35636f0e53b0e9296caca2685bc0`.

With Elan and network access, run `lake update` and `lake exe cache get` here to obtain the pinned dependencies, then run:

    python -B formal/replay.py --lean "<direct Lean binary from elan which lean>" --packages ".lake/packages"

Use an absolute Lean binary path, not the Elan shim. With dependencies already present, the replay runs offline. It checks the Mathlib Git revision but does not authenticate the dependency binaries. It compiles 75 proof sources in a fresh temporary directory, checks 190 named axiom reports, and rejects warnings or proof placeholders. The expected transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. A named report is not a count of different theorems. `--heat-only` is a partial run and does not check the power-time results.

Use the [statement map](FORMAL-SCOPE.md) to find the main declarations. The [replay script](formal/replay.py) and [reference transcript](formal/replay.txt) accompany all 75 [Lean sources](formal/). For the power-time event theorem, start with [PowerSplit.lean](formal/PowerSplit.lean). The files preserve the audited source bytes, including historical review labels in comments.

## Exact controls

With SymPy 1.14.0, run:

    python -B formal/controls.py
    python -B checks/census/controls.py

These finite controls independently construct polynomials, check exact counts and rational isolations, and reject deliberately wrong cases. They do not establish arbitrary-degree results. The two controls transcripts and the Lean transcript are included; platform details and line endings can differ.

## Integrity and licence

The included PDF was built with Tectonic (`tectonic --untrusted manuscript.tex`). Page breaks can vary by engine. To verify the archived files before building, run `sha256sum --check --strict SHA256SUMS` from this directory with GNU coreutils. The [manifest](SHA256SUMS) covers the PDF, TeX, instructions, formal sources, scripts and reference outputs.

The [repository's MIT licence](https://github.com/Martin123132/cubic-jensen-collisions/blob/appell-powers-rc2/LICENSE) covers the original manuscript and verification materials. Dependencies retain their own terms.
