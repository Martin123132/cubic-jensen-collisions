# Cubic Jensen collisions

**Martin Ollett**

Mathematical and computational contributions by **OpenAI Codex**. [Who did what](CONTRIBUTIONS.md) · [Attribution for papers 1–6](ATTRIBUTION.md) · Research history and attribution: [paper 7](eventual-squarefreeness/PROVENANCE.md) · [paper 8](all-degree-squarefreeness/PROVENANCE.md) · [paper 9](recovery-thresholds/PROVENANCE.md) · [paper 10](sextic-recovery/PROVENANCE.md) · [paper 11](sextic-stability/PROVENANCE.md) · [paper 12](sextic-timing/PROVENANCE.md) · [paper 13](sextic-root-positions/PROVENANCE.md)

Thirteen research drafts for independent review, organised into two series:

- [Part I: Polynomial Collisions and Heat Flow](#part-i-polynomial-collisions-and-heat-flow) (papers 1–5 and 7–13). Which roots collide, and how accurately can the collision record recover the original polynomial? [Read paper 13](sextic-root-positions/paper-thirteen.pdf).
- [Part II: Local Fields and Trace Forms](#part-ii-local-fields-and-trace-forms) (paper 6). How many digits of a cubic trace form identify a local field? [Read paper 6](editions/06-cubic-traces.pdf).

## Part I: Polynomial Collisions and Heat Flow

Martin Ollett's [zero-motion studies](quartic-separation/PROVENANCE.md) began in 2025. His heat-flow project recorded [local Hermite splitting in July 2026](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/pull/3) and [the cubic model and $D^{-4/3}$ correction in August](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/pull/7). The December papers develop that calculation into a uniform finite-degree result and study collisions of the model itself.

**[Attribution edition 1](editions/)** incorporates the source clarifications into papers 1–6. Papers 7–13 include these distinctions in their own provenance records. The reviewed versions, page numbers and verification packages remain available below.

| Paper | Reading version | Reviewed version | Check |
| --- | --- | --- | --- |
| **1. Cubic Jensen limits and the order of real collisions** · Revision 3 | [PDF, 10 pages](editions/01-jensen.pdf) · [TeX](editions/01-jensen.tex) · [Attribution](ATTRIBUTION.md#1-finite-jensen-limits) | [PDF](paper/Cubic-Jensen-collisions-v3.pdf) · [TeX](paper/Cubic-Jensen-collisions-v3.tex) | [Referee brief](paper/JENSEN_REFEREE_v3.md) · [Verification](#reproduce-the-revision-3-checks) |
| **2. Sharp curvature bounds for first collisions in a cubic Appell family** · Companion 1.1 | [PDF, 15 pages](editions/02-curvature.pdf) · [TeX](editions/02-curvature.tex) · [Attribution](ATTRIBUTION.md#2-sharp-curvature) | [PDF](companion/convexity.pdf) · [TeX](companion/convexity.tex) | [Referee brief](companion/REFEREE.md) · [Verification](companion/README.md#reproduce-the-proof-checks) |
| **3. No nonreal collisions at real times for cubic Appell powers** · RC2 | [PDF, 8 pages](editions/03-appell-powers.pdf) · [TeX](editions/03-appell-powers.tex) · [Attribution](ATTRIBUTION.md#3-real-time-collisions) | [PDF](appell-powers/Cubic-Appell-Powers.pdf) · [TeX](appell-powers/manuscript.tex) · [Supplement](appell-powers/proof-supplement.tex) | [Lean statements](appell-powers/FORMAL-SCOPE.md) · [Verification](appell-powers/README.md#replay-the-formal-statements) |
| **4. Packing double roots of cubic Appell polynomials** · RC1 | [PDF, 6 pages](editions/04-packing.pdf) · [TeX](editions/04-packing.tex) · [Attribution](ATTRIBUTION.md#4-contact-packing) | [PDF](contact-packing/Packing-double-roots.pdf) · [TeX](contact-packing/Packing-double-roots.tex) | [Lean theorem](contact-packing/formal/TheoremA.lean) · [Proof map](contact-packing/formal/PROOF.md) · [Verification](contact-packing/README.md#replay-the-formal-proof) |
| **5. Quartic separation and triple contacts of cubic Appell polynomials** · RC4 | [PDF, 8 pages](editions/05-quartic-separation.pdf) · [TeX](editions/05-quartic-separation.tex) · [Attribution](ATTRIBUTION.md#5-quartic-separation) | [PDF](quartic-separation/Quartic-separation.pdf) · [TeX](quartic-separation/Quartic-separation.tex) · [Provenance](quartic-separation/PROVENANCE.md) | [Lean statements](quartic-separation/FORMAL-SCOPE.md) · [Verification](quartic-separation/README.md#rebuild-the-lean-proof) · [Exact checks](quartic-separation/README.md#check-the-payload) |
| **7. Eventual squarefreeness of the cubic heat discriminant** · RC1 | [PDF, 18 pages](eventual-squarefreeness/paper-seven.pdf) · [TeX](eventual-squarefreeness/paper-seven.tex) · [Provenance](eventual-squarefreeness/PROVENANCE.md) | [Original RC1 ZIP](archives/eventual-squarefreeness-RC1.zip) | [Referee guide](eventual-squarefreeness/README.md#guide-for-the-referee) · [Verification](eventual-squarefreeness/README.md#reproduce-the-checks) |
| **8. Squarefreeness of the cubic heat discriminant in all degrees** · RC2 | [PDF, 34 pages](all-degree-squarefreeness/paper-eight.pdf) · [TeX](all-degree-squarefreeness/paper-eight.tex) · [Provenance](all-degree-squarefreeness/PROVENANCE.md) | [Original RC2 ZIP](archives/all-degree-squarefreeness-RC2.zip) | [Lean theorems](all-degree-squarefreeness/formal/Z01Assembly.lean) · [Axiom audit](all-degree-squarefreeness/formal/Z02Audit.lean) · [Replay instructions](all-degree-squarefreeness/README.md#replay-from-an-unpacked-copy) |
| **9. Two recovery thresholds for cubic Appell polynomials** · RC2 | [PDF, 11 pages](recovery-thresholds/paper-nine.pdf) · [TeX](recovery-thresholds/paper-nine.tex) · [Provenance](recovery-thresholds/PROVENANCE.md) | [RC2 ZIP](archives/recovery-thresholds-RC2.zip) | [Lean proof map](recovery-thresholds/README.md#where-to-check-the-proofs) · [Reconstruction example](recovery-thresholds/README.md#try-the-sextic) · [Replay instructions](recovery-thresholds/README.md#replay-from-the-repository) |
| **10. Sharp global recovery of sextics from heat collisions** · RC1 | [PDF, 9 pages](sextic-recovery/paper-ten.pdf) · [TeX](sextic-recovery/paper-ten.tex) · [Provenance](sextic-recovery/PROVENANCE.md) | [Original RC1 ZIP](archives/sextic-recovery-RC1.zip) | [Lean theorems](sextic-recovery/formal/Recovery.lean) · [Proof map](sextic-recovery/formal/README.md#proof-map) · [Replay instructions](sextic-recovery/README.md#review-and-replay) |
| **11. The sharp stability jump for sextic heat records** · RC1 | [PDF, 11 pages](sextic-stability/paper-eleven.pdf) · [TeX](sextic-stability/paper-eleven.tex) · [Provenance](sextic-stability/PROVENANCE.md) | [Original RC1 ZIP](archives/sextic-stability-RC1.zip) | [Lean theorems](sextic-stability/formal/Spectrum.lean) · [Proof map](sextic-stability/README.md#reading-the-proof) · [Replay instructions](sextic-stability/README.md#offline-replay) |
| **12. Sharp Lipschitz recovery of sextics from unlabelled collision times** · RC2 | [PDF, 10 pages](sextic-timing/paper-twelve.pdf) · [TeX](sextic-timing/paper-twelve.tex) · [Provenance](sextic-timing/PROVENANCE.md) | [Original RC2 ZIP](archives/sextic-timing-RC2.zip) | [Lean theorems](sextic-timing/formal/SharpLaw.lean) · [Proof map](sextic-timing/README.md#where-to-check-the-proofs) · [Replay instructions](sextic-timing/README.md#offline-replay) |
| **13. Sharp two-way stability for sextic roots and collision times** · RC1 | [PDF, 12 pages](sextic-root-positions/paper-thirteen.pdf) · [TeX](sextic-root-positions/paper-thirteen.tex) · [Provenance](sextic-root-positions/PROVENANCE.md) | [Original RC1 ZIP](archives/sextic-root-positions-RC1.zip) | [Inverse theorem](sextic-root-positions/formal/inverse/AllPairs.lean) · [Forward theorem](sextic-root-positions/formal/forward/Spectrum.lean) · [Proof map](sextic-root-positions/README.md#formal-proof-map) · [Replay instructions](sextic-root-positions/README.md#offline-replay) |

### Sharp two-way stability for sextic roots and collision times RC1

[Paper 13](sextic-root-positions/paper-thirteen.pdf) compares the starting positions of six roots with the fifteen complex times at which roots collide. On bounded sets of centred monic sextics, the sharp exponent is **1/5 from times to positions** and **1/3 from positions to times**. Both distances match entries with multiplicity. The spatial comparison allows one reflection of the whole list.

[Five roots approaching one point](sextic-root-positions/paper-thirteen.pdf#page=3) force the inverse exponent. In the [forward example](sextic-root-positions/paper-thirteen.pdf#page=10), the six starting roots stay separated but approach a common collision at a later time. Both examples have six distinct real roots, fifteen distinct times per input and the same coefficient of degree four. In every degree $n\ge 2$, the [forward estimate](sextic-root-positions/paper-thirteen.pdf#page=8) has optimal exponent $2/n$, even without centring.

The [two Lean builds](sextic-root-positions/README.md#formal-proof-map) cover 536 named declarations. From the repository root, check the archive, saved axiom reports and nine arithmetic suites without recompiling Lean:

```sh
python -B sextic-root-positions/verify.py --files-only --packet archives/sextic-root-positions-RC1.zip
```

[RC1 ZIP](archives/sextic-root-positions-RC1.zip) SHA-256: `541d53afc21a0f5764c0ca0aff3c1f75c0c4b53947d852647a04a7b15311fc9e`. The reviewed files retain their prepublication label.

### Sharp Lipschitz recovery of sextics RC2

[Paper 12](sextic-timing/paper-twelve.pdf) asks what changes when we compare the fifteen collision times directly instead of comparing the coefficients of the polynomial they define. The sharp inverse exponent rises from **1/5 to 1**. Match the complex times with multiplicity to minimise the largest discrepancy. On bounded coefficient sets, that discrepancy controls the distance between two centred monic sextics up to reflection, even if all fifteen times coincide.

The exponent is sharp even when both sextics have six distinct real roots, fifteen distinct complex collision times and the same coefficient of degree four. [Section 9](sextic-timing/paper-twelve.pdf#page=9) compares this fixed example and the two-input estimate with Jin's Theorem 5.5 and Remark 5.6. The [verification guide](sextic-timing/README.md#offline-replay) covers 70 Lean modules and 395 axiom reports, with no native decisions.

From the repository root, compare the files with the archive and run the six arithmetic checks without recompiling Lean:

```sh
python -B sextic-timing/verify.py --files-only --packet archives/sextic-timing-RC2.zip
```

[RC2 ZIP](archives/sextic-timing-RC2.zip) SHA-256: `6198a7a8d6867309a94ac4642edc1f5cd579c63deb7068f965fae7f8d34a0ea5`.

### The sharp stability jump for sextic heat records RC1

[Paper 10](sextic-recovery/paper-ten.pdf) shows that ten measurements identify a real centred monic sextic up to reflection. [Paper 11](sextic-stability/paper-eleven.pdf) asks what the eleventh measurement buys when the data are noisy. It raises the sharp uniform inverse Hölder exponent from **1/9 to 1/5**, even for sextics with six distinct real roots. No later coefficient improves the exponent. Over the complexes, the sharp exponent is **1/5** from twelve measurements onwards.

The estimate compares two inputs on bounded coefficient sets, using one reflection for all odd coefficients. The measurements are successive coefficients of the monic heat discriminant, starting just below its leading term. They are not individual collision times. The [Lean theorems](sextic-stability/formal/Spectrum.lean) cover the bounds and their sharpness. The [verification guide](sextic-stability/README.md#offline-replay) covers all 51 modules and [236 axiom reports](sextic-stability/formal/axioms.txt), with no native decisions.

From the repository root, check the files against the reviewed archive and rerun the exact determinant tests:

```sh
python -B sextic-stability/verify.py --files-only --packet archives/sextic-stability-RC1.zip
```

This is the public release of the unchanged [RC1 review package](archives/sextic-stability-RC1.zip). Its private-draft labels describe the review stage. ZIP SHA-256: `59a0240351e6fe61722ffc8dd17453fead525506fb9350b8e2d687c8664f6308`.

### Sharp global recovery of sextics RC1

[Paper 10](sextic-recovery/paper-ten.pdf) asks how many consecutive coefficients of the heat-collision record distinguish **every pair** of centred monic sextics up to reflection. The sharp answer is **10 over the reals** and **12 over the complexes**. The real threshold still holds for [six distinct real roots](sextic-recovery/paper-ten.pdf#page=6), and the complex threshold still holds for squarefree collision records.

[Section 4](sextic-recovery/paper-ten.pdf#page=4) gives the only inequivalent pair matching through ten, up to the stated transformations. That pair still agrees through eleven and first differs at twelve. The [Lean proof](sextic-recovery/formal/Recovery.lean) includes both sharpness constructions, with 22 modules, [116 axiom reports](sextic-recovery/formal/axioms.txt) and no native decisions.

From the repository root, check the public files and arithmetic with Python 3.10 or newer:

```sh
python -B sextic-recovery/verify.py --files-only
```

The [full Lean replay](sextic-recovery/README.md#review-and-replay) is separate. The [sealed RC1 ZIP](archives/sextic-recovery-RC1.zip) preserves the original review copy. ZIP SHA-256: `07571b955727abd87553c76931685d4075092d2841089ee9bde48cacec44ccfd`.

### Two recovery thresholds RC2

[Paper 9](recovery-thresholds/paper-nine.pdf) asks the inverse question. For degree $n\ge 3$, the first $n$ record coefficients identify a specified cubic Appell source up to reflection among all centred monic complex polynomials of that degree. When the cubic parameter is nonzero, distinguishing **every pair in a neighbourhood** requires the first $2n-3$. Both lengths are sharp. [Theorem C](recovery-thresholds/paper-nine.pdf#page=4) classifies all sources that the shorter prefix identifies up to reflection.

The [Lean proof](recovery-thresholds/formal/) covers both coefficient thresholds and the classification, with 28 modules, 260 axiom reports and no native decisions. To compare the [sealed RC2 ZIP](archives/recovery-thresholds-RC2.zip) with the checkout and replay the arithmetic examples, use Python 3.13 with `python-flint==0.9.0`:

```sh
python -B recovery-thresholds/verify.py --checks-only --packet archives/recovery-thresholds-RC2.zip
```

The [full Lean replay](recovery-thresholds/README.md#replay-from-the-unpacked-zip) is separate. ZIP SHA-256: `f5a8520d4a188a2abf08f3c7ae2fed8b13b315c17d544c49344c4b2e4b25ce1d`.

### Squarefreeness in all degrees RC2

[Paper 8](all-degree-squarefreeness/paper-eight.pdf) removes the degree restriction in paper 7. For **every natural degree and every complex heat**, the cubic Appell polynomial has at most one multiple root. When present, it is exactly double. Equivalently, the discriminant in the heat variable is squarefree. This does not assert squarefreeness after an arbitrary change of time.

The [Lean proof](all-degree-squarefreeness/formal/) has no outstanding mathematical hypotheses. From degree 10,726,905,041 onwards it needs no compiled decisions. The finite range uses **55 compiled Boolean decisions** via `native_decide`, so the full verification trusts compiled evaluation and is not kernel-only. The [replay guide](all-degree-squarefreeness/README.md) separates these checks from the ordinary proof and the independent arithmetic controls.

Quick checks from the repository root, using Python 3.13 and the standard library:

```sh
python -B all-degree-squarefreeness/formal/replay.py --check-only
python -B all-degree-squarefreeness/formal/check_paper.py
```

These commands check the package and selected arithmetic, not the full Lean build. The [sealed review ZIP](archives/all-degree-squarefreeness-RC2.zip) preserves the original labels and has SHA-256 `a6400915d174faa8d4aba9f7d6ecb7948583eac7318b8b8b722c37a5a55b48b5`.

### Eventual squarefreeness RC1: the unperturbed family

Paper 5 separates collisions by varying the quartic coefficient. [Paper 7](eventual-squarefreeness/paper-seven.pdf) fixes that coefficient at zero. For every sufficiently large degree, at **every complex heat**, the cubic Appell polynomial has at most one multiple root. Equivalently, its heat discriminant has exactly $n(n-1)/2$ distinct complex zeros.

If any degree is exceptional, the **least** such degree satisfies $\log n < 8000$. This is not a bound on the last exception or a claim that exceptions exist.

With Python 3.13 and python-flint 0.9.0, run `python -B eventual-squarefreeness/verify.py` from the repository root. The [four arithmetic checks](eventual-squarefreeness/README.md#reproduce-the-checks) test finite cases of the written argument. The theorems are not Lean-certified.

### Quartic separation RC4: complex collision times

If two double roots at distinct locations $a$ and $a'$ share a heat $v$, how can we tell their collision times apart? Under the quartic perturbation with parameter $r$, the difference between the two heat velocities is

$$
q_a'(0)-q_{a'}'(0)=4(a-a').
$$

In each fixed degree, the heat discriminant is squarefree for all sufficiently small **nonzero** complex $r$. This does not assert squarefreeness at $r=0$. The paper also gives the signed splitting law at an isolated triple spatial root and the leading coefficient of the outer discriminant. The [project history](quartic-separation/PROVENANCE.md) traces the question back to the earlier zero-motion experiments. The [verification package](quartic-separation/) includes the Lean sources, replay instructions and four exact checks.

### Contact packing RC1: simultaneous collisions

Fix a heat $q$ and a degree $n\ge4$. Over an algebraically closed field of characteristic zero or characteristic $p>n$, the number $K$ of distinct double roots satisfies

$$
8K\le 3n+2,\qquad q=0\ \Longrightarrow\ 8K\le3n.
$$

The only way to have all $\lfloor n/2\rfloor$ pairs collide is $n=5$, characteristic $53$ and $q^3=-1$. At $q=-1$, neither double root is visible in the prime field. The [verification package](contact-packing/) includes the Lean proof of both bounds and the classification, plus exact checks of the examples.

### Cubic Appell powers RC2: real collisions

At real heat, every nonreal zero of the cubic Appell family is simple. At any **nonzero real** power-time collision, one conjugate pair becomes two real roots as time increases. They are the two smallest real roots when $\lambda t_0>0$ and the two largest when $\lambda t_0<0$. In degree $n$, the pair in a fixed disk satisfies

$$
\lim_{t\to t_0}\frac{(x(t)-y(t))^2}{t-t_0}=\frac{4}{3n}.
$$

The numerator is the complex square, not the squared distance. The [verification package](appell-powers/) includes the Lean sources, a replay script and exact finite checks. The [statement map](appell-powers/FORMAL-SCOPE.md) distinguishes the formal results from the paper's alternative analytic proofs.

### Companion 1.1: sharp curvature in degree

Let $q_n$ be the first collision time in degree $n$ and $a_n=(-8q_n/3)^3$. Theorem 1 gives sharp bounds for the change in successive gaps:

$$
B_4 \le B_n = n^{3/2}(a_{n+1}-2a_n+a_{n-1}) \le B_{13}, \qquad n\ge 4.
$$

Only degree 4 attains the minimum and only degree 13 attains the maximum. Corollary 2 uses strict convexity to show that the first adjacent comparison determines the optimal stability shift for **every** starting degree. Appendix A shows why knowing which pair collides is not enough to prove convexity.

The [companion folder](companion/) contains the standalone argument and a separate verification package. Use a fresh environment for each paper: the companion requires python-flint 0.9.0 and Revision 3 requires 0.8.0. [Verification runs for Revision 3 and the companion](https://github.com/Martin123132/cubic-jensen-collisions/actions/workflows/verify.yml).

### Revision 3: finite Jensen limits and collision order

Revision 3, 17 December 2026. Research draft for independent review. The results concern a fixed local cluster, conditional on a multiple zero. This is **not a proof of the Riemann Hypothesis** or a claim that a multiple zeta zero exists.

When the leading heat and finite Jensen effects cancel, what sets the next collision time? And which real roots meet?

- **Pages 2–3, 7–8:** The exact finite transform gives a local $D^{-4/3}$ time correction. Equation (6) bounds the full normalized remainder, including the higher initial Taylor terms. Page 8 shows why dropping those terms changes a sign.
- **Pages 4–5:** For the limiting cubic Appell family, increasing $q$ removes the two largest remaining real roots at each real contact. The ordering reverses in the original Jensen variable within this cluster.
- **Page 6:** Equation (10) bounds the scaled distance from first contact to the sign change in the boundary identity. The lower bound $175/27$ is attained only by the cubic. This is not a root-spacing estimate.
- **Pages 9–10:** Related results, references and limits of the claims. [Provenance](PROVENANCE.md) distinguishes the August notes from the December proofs.

### Reproduce the Revision 3 checks

Use 64-bit Python 3.13 in a fresh environment. No RH checkout, private data or external computation service is needed. After installing the dependencies the tests run offline.

**Windows PowerShell**

```powershell
py -3.13 -m venv .venv
.\.venv\Scripts\python.exe -m pip install --only-binary=:all: -r requirements.txt
.\.venv\Scripts\python.exe verify.py
```

**Linux or macOS** (where binary wheels are available)

```sh
python3.13 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements.txt
.venv/bin/python verify.py
```

Expected final line: `All 5 checks reproduced.` The runner verifies [SHA256SUMS](SHA256SUMS), works in a temporary directory and never rewrites the saved results. Use this command instead of the flat-folder commands in the original referee brief. The order checker compares bytes; the other four compare parsed JSON. Use the pinned versions because symbolic isolating intervals and printed ball radii can vary by version.

| Scope | Program | Reference result |
| --- | --- | --- |
| 64 real collision events, degrees 2–16 | [Order](verification/check_order.py) | [Brackets and separators](results/order_checks.json) |
| Cubic equality and strict bound in degrees 4–16 | [Edge margin](verification/check_edge_margin.py) | [Rational barriers](results/edge_margin.json) |
| Seven exponential-input tests at two precisions | [Remainder](verification/check_remainder.py) | [Enclosures](results/remainder_checks.json) |
| Supplement: recurrence, first correction and finite models | [Exact algebra](verification/verify_cubic.py) | [Comparisons](results/checks.json) |
| Supplement: five finite contacts for the cosine-cubed input | [Cosine family](verification/cosine_test.py) | [Interval certificates](results/cosine.json) |

The first three are the revision 3 checks. The last two preserve earlier computational work. Finite tests can expose mistakes; they do not establish the all-degree proofs, novelty or peer review.

To rebuild the reviewed Revision 3 PDF, run `tectonic paper/Cubic-Jensen-collisions-v3.tex --outdir <separate-output-directory>` with an existing output directory. Different TeX installations and build dates may change the PDF bytes. The archived PDF is checked as supplied.

## Part II: Local Fields and Trace Forms

| Paper | Attribution edition 1 | Reviewed version | Check |
| --- | --- | --- | --- |
| **6. The precision of cubic trace forms in a wild Eisenstein family** · RC1 | [PDF, 7 pages](editions/06-cubic-traces.pdf) · [TeX](editions/06-cubic-traces.tex) · [Attribution](ATTRIBUTION.md#6-cubic-trace-precision) | [PDF](wild-cubic-traces/Cubic-trace-precision.pdf) · [TeX](wild-cubic-traces/Cubic-trace-precision.tex) | [Lean proof map](wild-cubic-traces/FORMAL-SCOPE.md) · [Replay instructions](wild-cubic-traces/README.md#replay-the-formal-proof) · [Sealed ZIP](archives/wild-cubic-traces-RC1.zip) |

Suppose we know the values of $x\mapsto\operatorname{Tr}(x^3)$ only to finite precision, and the integral basis is unknown. For the fields generated by

$$
X^e+eaX^{e-1}+p,\qquad e=p^t,\quad p>3\text{ prime},\quad t\ge1,\quad a\in\mathbb Z_p^\times,
$$

Theorem A gives the sharp uniform threshold: **$2t+2$ base-$p$ digits** identify the field up to isomorphism within this family. At $p=7$ and degree $49$, the six fields form three indistinguishable pairs at digits four and five. Digit six separates all six fields. Theorem B gives one explicit change of basis that works throughout the intermediate range.

### Verify paper 6

From the repository root, with Python 3.10 or newer:

```sh
python -B wild-cubic-traces/verify.py --controls
```

Alternatively, unpack the [sealed RC1 archive](archives/wild-cubic-traces-RC1.zip) into an empty directory and run the same command from that directory. The verifier checks 52 file hashes, the exact inventory and two arithmetic suites. Keep Git metadata and build outputs outside the extracted `wild-cubic-traces/` folder.

ZIP SHA-256: `e80631ff5cfb6b14cd48af682744be76c68b285ce8a825b743740803d2533e2c`

The [Lean replay](wild-cubic-traces/README.md#replay-the-formal-proof) is separate from the arithmetic checks. It rebuilds 39 modules against pinned, prebuilt Mathlib and compares 219 axiom reports with the [reference transcript](wild-cubic-traces/formal/replay.txt).

## History and citation

For the corrected texts of papers 1–6, cite Martin Ollett, the paper title, the base version listed below, and **Attribution edition 1, 21 December 2026**. The [edition index](editions/) links the self-contained sources to their reviewed counterparts. The original citations and the verification records refer to the base versions.

The [August cubic-layer note](https://github.com/Martin123132/The-Riemann-Hypothesis-as-a-Dynamical-Rigidity-Theorem-for-the-Heat-Flow-of-Zeta-Zeros/blob/ddefc5c910ac388c143274afb56daa6ce01489e9/outputs/jensen_window_pf_newman_arbitrary_multiplicity_secondary_cubic_layer_gate.md) stays in the original repository. Use [CITATION.cff](CITATION.cff) for Revision 3. Cite the other papers separately:

Martin Ollett. [Sharp curvature bounds for first collisions in a cubic Appell family](companion/convexity.pdf). Research draft 1.1, 18 December 2026.

Martin Ollett. [No nonreal collisions at real times for cubic Appell powers](appell-powers/Cubic-Appell-Powers.pdf). Research draft RC2, 20 December 2026.

Martin Ollett. [Packing double roots of cubic Appell polynomials](contact-packing/Packing-double-roots.pdf). Research draft RC1, 20 December 2026.

Martin Ollett. [Quartic separation and triple contacts of cubic Appell polynomials](quartic-separation/Quartic-separation.pdf). Research draft RC4, 20 December 2026.

Martin Ollett. [The precision of cubic trace forms in a wild Eisenstein family](wild-cubic-traces/Cubic-trace-precision.pdf). Research draft RC1, 21 December 2026.

Martin Ollett. [Eventual squarefreeness of the cubic heat discriminant](eventual-squarefreeness/paper-seven.pdf). Research draft RC1, 23 December 2026.

Martin Ollett. [Squarefreeness of the cubic heat discriminant in all degrees](all-degree-squarefreeness/paper-eight.pdf). Research draft RC2, 24 December 2026.

Martin Ollett. [Two recovery thresholds for cubic Appell polynomials](recovery-thresholds/paper-nine.pdf). Research draft RC2, 24 December 2026.

Martin Ollett. [Sharp global recovery of sextics from heat collisions](sextic-recovery/paper-ten.pdf). Research draft RC1, 24 December 2026.

Martin Ollett. [The sharp stability jump for sextic heat records](sextic-stability/paper-eleven.pdf). Research draft RC1, 25 December 2026.

Martin Ollett. [Sharp Lipschitz recovery of sextics from unlabelled collision times](sextic-timing/paper-twelve.pdf). Research draft RC2, 25 December 2026.

Martin Ollett. [Sharp two-way stability for sextic roots and collision times](sextic-root-positions/paper-thirteen.pdf). Research draft RC1, 26 December 2026.

## Licence

The [MIT License](LICENSE) covers this project's original code, manuscripts (TeX and PDF), documentation and verification materials. Third-party material and dependencies retain their own terms. Academic citation is appreciated but is not an additional licence condition.
