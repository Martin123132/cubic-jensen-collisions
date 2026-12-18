# Referee brief | Sharp curvature bounds

[Manuscript](convexity.pdf) | [Verification instructions](README.md)

**Primary question:** Does the proof identify the first collision for every degree and establish both sharp inequalities, with the two claimed unique equality cases? The order of the shifts follows from strict convexity; knowing the optimal shift for the sequence beginning at 3 would not by itself give strict convexity at every degree.

## Suggested order of attack

1. **Identify the root, pp. 4 and 7.** Derive the oriented boundary identity independently, checking the sign for negative heat parameter. Establish that the top critical value $M_n$ crosses zero precisely at first loss. In the induction, check the strict sign at the moving test point over the entire half-open interval. Why is exactly one root to its right, and why does the new degree's double root have to be that root of the derivative? In particular, do not accept local uniqueness of a solution to $G=G_x=0$ as a global first-contact argument.
2. **Audit the finite anchor, pp. 5-6.** Treat the integer rows as adversarial input. Verify the order of the time brackets (the sign reverses between $c$ and $q$), the top critical-point bracket, the lower tangent at the upper spatial endpoint, and the conversion of all four rectangle corners to the uniqueness box at 1,024. Check that the last finite row is used for center 1,024 and that the induction is anchored at degree 1,024, not 1,025.
3. **Check the analytic error, pp. 6 and 9-11.** Recover the positive contour normalization at integer degree and $G_s=G_{xx}$ at fixed $x,\varepsilon$. The power series is used on $[0,6]$ only. Separate the artificial extension of the finite sum from the tail of the true ray. Pay both derivatives of the moving endpoint, including $2g_\varepsilon R'+g_r(R')^2+gR''$. Check the bound on each requested derivative, not only on the function.
4. **Check the interval argument, p. 12.** Compare `continuum.py` and `errors.py` with Sections 7-10. In the contraction test the equation order is $(G_x,G)$ and the variable order is $(x,s)$. Verify radii, joining of adjacent panels, the extension of the vertical strip by $1/64$, and the use of the inner box for the derivative bounds. The certificate covers positive $\varepsilon$ down to zero as an open endpoint. It does not assume a convergent contour integral at zero.
5. **Recover sharpness, pp. 1, 3, 5 and 8.** Recompute both extremal comparisons with squared positive integer bounds, particularly the close degrees 12, 13 and 14. Differentiate $A(m)$ before using the triangular-weight identity. Verify that $(2.90,3.37)$ for every tail center is strictly inside the two finite extremal bounds. The figure and the limiting value are not substitutes for this separation.
6. **Try to reverse the shift comparison, p. 2.** Check the real cube-root normalization and show $L_{n-1}(d)>L_n(d)$ exactly when $d<d_n$. At $d=d_{r+1}$ the first comparison is an equality: this endpoint is a supremum for strict decrease, not an attained maximum. Check that requiring a unique first tie for every starting degree gives the converse under positive increments.
7. **Test scope, p. 13.** Verify the quartic barriers and discriminant in the quintic example and the common rescaling. The example changes the higher logarithmic coefficients. It rules out deduction from ordering alone, not an extension under additional hypotheses.

## What to report

Please distinguish an incorrect formula, a gap in an implication, a discrepancy between text and implementation, and a failure to reproduce a transcript. Include the page, degree or panel, and the first failed inequality where possible. If an earlier result implies either sharp bound under a change of normalization, identify the mapping and its equality cases.

The two main verifiers are `finite.py` and `continuum.py`. Restarting from proposed floating-point roots, reproducing the plot or rerunning a selected set of degrees is supplementary. The manuscript does not claim unimodality, a general Appell theorem, a result on actual zeta zeros, or independent human peer review.
