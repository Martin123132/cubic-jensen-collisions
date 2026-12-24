# Sharp global recovery of sextics from heat collisions

**Martin Ollett · Paper ten · Research draft RC1 · 24 December 2026**

[Manuscript](paper-ten.pdf) | [TeX](paper-ten.tex) | [Research provenance](PROVENANCE.md) | [Formal proof guide](formal/README.md) | [Original RC1 ZIP](../archives/sextic-recovery-RC1.zip)

For centred monic sextics, the shortest consecutive prefix of the monic collision record that identifies **every** input up to reflection has length **10 over the reals** and **12 over the complexes**. These lengths hold even with six distinct real roots or, respectively, with squarefree time records.

Section 4 describes the only nontrivial match through ten. It always persists through eleven. Section 6 gives two different real inputs with six distinct roots, agreeing through nine, at a single explicit heat shift. Section 8 distinguishes prefix length from the number of selected measurements and lists the Lean declarations.

## Review and replay

From this directory, use Python 3.10+ without optimisation. The first command checks the [public manifest](SHA256SUMS), both arithmetic suites and the coverage of the saved axiom reports. It does not compile Lean.

```text
python -B verify.py --files-only
```

To also rebuild all 22 Lean sources in a fresh temporary directory and compare all 116 live axiom reports:

```text
python -B verify.py --lean PATH_TO_LEAN --packages PATH_TO_LAKE_PACKAGES
```

Use the Lean 4.34.0-rc2 executable, Git and a populated Lake packages directory containing the pinned Mathlib and built dependencies. See [the formal guide](formal/README.md) for exact revisions. No dependencies are downloaded. The Lean build is serial. The saved reports are not a substitute for compiling.

The integer verifier in [checks](checks/verify.py) uses a power-sum determinant. The formal proof uses a fraction-free resultant calculation. [Additional controls](formal/controls.py) use direct Sylvester determinants. The controls in characteristic 1069 are deliberately retained; the theorems do not assert those thresholds over finite fields.

To typeset in a separate existing output directory with a populated Tectonic cache:

```text
tectonic -C --untrusted --outdir PATH_TO_OUTPUT_DIRECTORY paper-ten.tex
```

## Original review copy

The [sealed RC1 ZIP](../archives/sextic-recovery-RC1.zip) retains the review labels. The public copy updates the manuscript labels, these instructions and their hashes. The provenance, proofs, certificates, verification files and transcripts are byte-identical to the reviewed copies. The [formal packet](formal/) retains its original labels and needs no outside research archives.

To check the original ZIP against its own manifest, extract it into a separate, empty directory and run this command from there, supplying the actual archive path:

```text
python -B verify.py --files-only --packet PATH_TO_ARCHIVE/sextic-recovery-RC1.zip
```

ZIP SHA-256: `07571b955727abd87553c76931685d4075092d2841089ee9bde48cacec44ccfd`.

OpenAI Codex contributed mathematical, computational, formalisation and drafting work. The reviews were AI-assisted, not human peer review.
