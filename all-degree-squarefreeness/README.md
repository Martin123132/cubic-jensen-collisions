# Squarefreeness of the cubic heat discriminant in all degrees

**Martin Ollett | Cubic Jensen Collisions, paper eight | RC2 | 24 December 2026**

Mathematical and computational contributions by [OpenAI Codex](https://openai.com/codex/). See Appendix E and reference [AI] in the manuscript.

RC2 revises the credit and attribution in RC1. The mathematical text, Lean sources and verification scripts are unchanged.

Public research draft for independent review. The [original RC2 archive](../archives/all-degree-squarefreeness-RC2.zip) preserves the review copy. This directory updates the draft labels, these instructions and the corresponding hashes. Use the manifest from the copy being checked. To use the archive comparison option, run the verifier from a fresh extraction of the ZIP, not from this public edition.

[Manuscript](paper-eight.pdf) · [TeX](paper-eight.tex) · [Research history, source use and contributions](PROVENANCE.md) · [Final declarations](formal/Z01Assembly.lean) · [Audit](formal/Z02Audit.lean)

For each degree, can two spatial double roots of the cubic Appell polynomial have exactly the same complex heat? The result is **no**. The discriminant with respect to the spatial variable is squarefree as a polynomial of heat. This is not a claim about a ramified reparametrization of time.

## Start here

The paper states the result and its trust boundary on page 1. Read sections 1 and 1a for the connection to the actual discriminant. Sections 2–9 cover the six local cases, 10–13 the product inequality, and 14–17 the finite proof. Section 18 and the final page map the argument to Lean. Appendices A–D give the local and elementary estimates. The article and executable proofs are intended to be read together.

The [final assembly](formal/Z01Assembly.lean) has no outstanding mathematical premises. It **does use 55 compiled Boolean decisions**. It is not a kernel-only verification.

| In namespace `CubicHeat.Sieve` | Meaning |
|---|---|
| `heat_squarefree n` | Squarefree heat discriminant of the family with phase xz + qz² + z³/12. |
| `normalized_squarefree n` | The same for phase xz + uz²/2 + z³/3. |
| `unique_at n q` | At most one multiple location, not existence of a collision at every heat. |

All three refer to arbitrary natural degree; the heat is complex. The recurrence and coefficient normalization are in section 1.

## What is checked where

| Degrees, inclusive | Evidence |
|---|---|
| 0–81 | [Small cases](formal/J01Small.lean) including degrees 0 and 1. |
| 82–720,751 | Job 00 proves either a trail or membership in the [77-degree list](formal/J02Special.lean). Each listed degree has its own proof. |
| 720,752–1,000,000,000 | Jobs 01–05 prove the middle requirements. |
| 1,000,000,001–10,726,905,040 | Jobs 06–54 prove the last requirements. |
| 10,726,905,041 onwards | [Upper theorem](formal/L16Combined.lean), `CubicHeat.Finish.upperHeat`, without compiled decisions. |

The [engine](formal/A00Engine.lean) is executable Lean using only Init. [D01Windows](formal/D01Windows.lean) proves the implication from `early = true` and `AllJobs` to the three integer witness premises, then to squarefreeness. Its inputs contain no polynomial or squarefreeness assumption. The degree-125 example and two failed alternative certificates are in D01Low125 through D06Mixed. Integer packing is checked with exact products and carry bounds; no native decision is used for a polynomial identity.

## Replay from an unpacked copy

No other research directory, server, repository checkout of the papers or download is required. The source archive does not contain Lean, Mathlib, native libraries or other built objects. Use a trusted toolchain and prebuilt dependencies. Python 3.13 with the standard library suffices for the Python checks. Use `-B` to avoid bytecode files and do not enable Python optimization.

From the directory containing this README:

```powershell
py -3.13 -B formal/replay.py --check-only
py -3.13 -B formal/check_paper.py
```

The first command verifies hashes, source order, import coverage, the exact decision statements, interval joins and audit counts. It does **not** run Lean. Append `--packet PATH_TO_ZIP` to compare every ZIP entry with the extracted copy. The second command tests numerical constants by rational enclosures, the two distance chains, the sharp last endpoint and the degree-125 origin tests by factorial extraction. It is not a replacement for the proof.

### Lean environment

- Tested with 64-bit Windows, Lean 4.34.0-rc2 commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`, matching leanc, and prebuilt Mathlib commit `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- Use the actual Lean binary. Set `$packs` below to a prebuilt Lake packages directory with mathlib, batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient and plausible. The replay checks the Lean banner and Mathlib Git HEAD. It does not rebuild or authenticate the prebuilt libraries.
- Work in a clean copy. The runner uses one Lean thread, a three-hour process budget and temporary build directories. A full replay includes the proof-only stage, so running both separately is optional.

```powershell
$lean = "$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/lean.exe"
$packs = (Resolve-Path "../formalization/.lake/packages").Path
py -3.13 -B formal/controls.py --lean "$lean"
py -3.13 -B formal/replay.py --lean "$lean" --packages "$packs" --proof-only
py -3.13 -B formal/replay.py --lean "$lean" --packages "$packs"
```

**Controls.** Expect 720,670 initial rows, of which 29 need the list on the executable route, 331,776 sampled boundary targets and 15 kernel controls. The 77 names were retained from an earlier, stricter trail test. Many now have a shorter proof. This is not a second complete sieve.

**Proof-only.** Rebuilds 68 compilation units through D02Audit. Expect 634 axiom reports permitting only `propext`, `Classical.choice` and `Quot.sound`. This proves the conditional implication and the full upper range. It does not supply the large Boolean values.

**Full.** Builds the same engine for native evaluation and checks all 55 jobs. The runner compares the engine object used on both routes. For each job it requires just that job's additional native dependency. The final two compilation units are built without loading the decision library. The seven final reports must have these extra dependencies:

| Result | Job indices |
|---|---|
| middleJobs | 01–05 |
| lastJobs | 06–54 |
| allJobs | 01–54 |
| primeInputs and each of the three final results | 00–54 |

This gives 125 compilation units and 696 audit reports, not 696 separate theorems of the paper. The compiler, generated native code and runtime are part of the trust boundary. The [source index](formal/units.txt) maps each compiled file to the original source modules in order. Imports and section wrappers for the first 11 units were grouped in the reviewed build.

**Resumption.** For a trusted local run, append `--checkpoint PATH` to the full command. Use a new empty directory outside the packet. Completed native jobs have a flushed JSONL journal. Reusing that directory checks its engine, source, output hashes and recorded reports, not the truth of a supplied cache. Never load another person's cache. The ordinary proof stage rebuilds each time. Omit this option for an independent clean run.

## Review questions

1. At a putative pole in sections 7–9, where is the second denominator first bounded? Does the first variation require the two lifted heats to coincide exactly?
2. In sections 10–13, does the last maximum argument retain a strict inequality when the block multiplier is divisible by the prime? Is the same algebraic number used at every place?
3. In the descent, why can the same bad-point count be used at different primes? Test the endpoint three and the non-prime-field obstruction at 67.
4. Check the initialization, least-factor argument, deadline equality and shortened last blocks against the actual job propositions. Inspect the final dependency sets, not merely the presence of a successful build message.

For the PDF, build `paper-eight.tex` with a TeX distribution providing Latin Modern and the packages listed in the preamble. The draft was typeset with Tectonic in cached, untrusted mode. Build outside the verified copy. This is a public draft for independent review, not a claim of human peer review.
