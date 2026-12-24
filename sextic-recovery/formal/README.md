# S2 | Sharp sextic recovery in Lean

Martin Ollett. Private verification packet, 24 December 2026.
OpenAI Codex contributed to the mathematics, formal proofs, checks and preparation.
The fixed shift -100 and sign grid came from the independent AI review of S1
relayed by Martin. That review concerned the written S1 result, not this Lean port.
S2 is not a publication or a claim of human review.

## Result

Start with **Recovery.lean**, especially `Sextic.classification`,
`exceptional_consequences`, `complex_witness` and `thresholds`. The quantifiers
range over *all* monic centred sextics. The input need not be squarefree.
Two inputs are identified if equal or related by x -> -x.

| Inputs | Smallest identifying prefix | Witness one row short |
| --- | ---: | --- |
| Complex | 12 | `plus`, `minus` |
| Complex, squarefree time records | 12 | same two inputs |
| Real | 10 | `real_witness` |
| Real with six distinct real roots | 10 | same two inputs after the explicit shift |

`Sext` means monic, degree 6 and zero coefficient at degree 5.
`heat` uses the actual spatial derivatives of the polynomial:
P + (u/2)P'' + (u^2/8)P'''' + (u^3/48)P''''''. Higher derivatives vanish in
degree six. `record` divides Mathlib's spatial discriminant of this polynomial
by -4031078400000 = -product(j^j, j=1,...,6). It is monic of degree 15.
`Matches k` compares descending coefficients 1,...,k, excluding the leading one.
The useful range is 0 to 15; at larger k natural subtraction repeats the
constant coefficient. The real case uses the polynomial's coefficients, not
a list filtered to real collision times. This packet concerns coefficient
prefixes. It does not require a formal Newton-sum correspondence.

## Complete exceptional fibre

`tenth_iff` and `eleventh_iff` have the same right-hand side. Apart from equality
and reflection, the **only** matches have a common heat shift t, a common
nonzero dilation l and v^2 = -21. In the chart of `F` the pair is

    F t (l^3) 0 0 (l^6*v),   F t (l^3) 0 0 (-(l^6*v))

with an optional reflection of the second member. Before the shift and
dilation these are x^6 + 40x^3 + 40 +/- 120 i sqrt(21). Taking either root
v takes care of the order. `unique_partner` proves uniqueness modulo reflection.
The ordered record difference has degree three with leading coefficient
-237120*v*l^24. Thus the first difference is at row 12. `simple_model` uses
a homogeneous Bezout identity for the record and its derivative, valid for
both signs and all allowed shifts and dilations. Its nonzero right side is
9898207382827491307200000000 times (l^2)^27. No reduction prime is assumed.

`Fibres.lean` also proves that rows 1, 3 through 10, and 12 suffice.
This is **not** a claim that ten is optimal among arbitrary sparse lists.

## Proof map

1. **Sextic, Rows, Remainders, Assemble, Pivots, Points, Heat.**
   The five fraction-free reductions relate a genuine polynomial resultant to
   the row table. The last reduction factors through two smaller minor identities.
   The pivots are proved nonzero as polynomials in heat, not assumed nonzero
   at individual times. `exists_F` is surjectivity of the coordinate chart.
   `heat_F` and `record_F` identify the actual operators.
2. **Prefix, Certificates, SwitchRows, Switches, Cases, Classification, Match.**
   The first row fixes a common shift. Prefix equality survives removal of
   that shift by the degree of the difference. Both integer identities from S1
   are checked in Lean. The two rescalings use l=(c+C)/10, m=(c-C)/10,
   w=(d-D)/(20m) in the first switch and w=(d-D)/(4c) in the middle
   switch. Here l is a local variable, not the final dilation. The separate
   zero-cubic case uses squares and cubes, with no nonzero assumption at zero.
3. **Exceptional, Simple.** Explicit records, exact degree of their difference
   and a Bezout proof that both are squarefree.
4. **RealShift, RealData, RealWitness.** `choose_y` proves existence of a root
   y in (3,4) of J = 49 y^9 + 77904 y^6 + 25608960 y^3 - 1791590400.
   For any such y take b=beta(y), c=+/-gamma(y), d=-1-b^2*y/4+c*y/2.
   The inputs are F(-100,1,b,c,d). `real_witness` proves agreement through
   nine, failure at ten, and inequivalence. The signs at
   -40,-20,-10,0,10,20,40 alternate +,-,+,-,+,-,+. Six applications of
   the intermediate value theorem give six strictly ordered roots in disjoint
   intervals. There is no floating-point choice of y or of the heat.
5. **Recovery, Fibres, S2Audit.** Public-facing mathematical statements within
   the private packet, the sparse corollary and all 116 named lemma/theorem
   axiom reports. The only allowed axioms are propext, Classical.choice and
   Quot.sound. No native decisions, placeholders or additional axioms.

## Reproduce privately

Unpack into its own directory. Python 3.10+ with the standard library suffices
for the inventory, saved report coverage and independent arithmetic:

    python -B replay.py --files-only

For a clean Lean replay use an already built Mathlib and its dependency
directory (the parent of the mathlib checkout) and the actual Lean binary:

    python -B replay.py --lean /path/to/bin/lean --packages /path/to/.lake/packages

Lean 4.34.0-rc2 commit 6a10ac8c22beadecabdbb0919c2b50214762f91d.
Mathlib 85e3a25e006c35636f0e53b0e9296caca2685bc0. Git is used to check
the latter revision. The replay is offline and builds only S2, serially in a
temporary directory with a 720-second timeout per module. Remainders is the
heaviest module. Passing --files-only does **not** recompile Lean.
Optionally supply --packet /path/to/S2.zip and/or --s1 /path/to/S1.zip
to compare all entries or verify the frozen S1 pin. S1 is not needed to build.
Frozen S1 ZIP SHA-256:

    ae49c79b9a498614ac7c34cef44484f3eaf415ce1ba2e351807c055b5a0739c7

**Controls.** A separate script evaluates 11 by 11 Sylvester determinants
without calling the formal row table. It checks 96 exact samples over
Z[v]/(v^2+21), and shifted algebraic examples reduced over primes 101 to
1999. Of 157 reduced pairs, 154 separate at row ten. The other three
are deliberately retained: at 1069 the middle certificate constant
5290236002304 is zero modulo the prime. Those pairs separate at eleven.
Their difference coefficients were cross-checked by separate symbolic
discriminants. A change to the spatial quartic coefficient is detected at
row one in all 157 cases. These are controls, not assumptions of the proof;
there is no finite-characteristic threshold claim.
