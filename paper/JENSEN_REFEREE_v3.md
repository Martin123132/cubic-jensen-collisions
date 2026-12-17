# Cubic Jensen limits and the order of real collisions | revision 3

For external mathematical review. No claim of publication, priority or a proof of RH. Martin Ollett is the human author. OpenAI Codex (GPT-5 family) contributed to the mathematics, drafting and computational verification. ChatGPT assisted with mathematical checks, and Dot investigated prior work. The specific roles are stated on page 1. This revision changes attribution and methods disclosure only. The author is responsible for verifying the arguments and references before submission.

Start with the ten-page PDF, especially equations (4)-(6), (8) and (10). The matching TeX source compiles with Tectonic. The three test programs use assertions; do not use optimized Python. Python 3.13, SymPy 1.14.0 and python-flint 0.8.0 were used for the saved outputs.

## Mathematical checks to challenge

1. Does the exact moving contour for finite exponential-type input justify the full normalized error and derivatives in (6)? Check which terms have been removed by centering. Compare to earlier fixed-index Meixner limits at negative parameters, especially c tending to -1. Positive orthogonality in this parameter range is not used.
2. Separate Hanan's fixed-sign criterion from use of his identity on a solution with a decaying tail. Does an existing result already locate every real double zero for this Appell family, including q < 0? For q >= 0 the polynomial identity on page 9 is enough. The ODE, energy identity and static root counts are classical.
3. Section 6 was added in revision 2. Recompute the factor of 2c, the sign of the other gaps at first contact, the normalized linear coefficient and the gamma moments in (10). Can the sharp cubic equality be independently recovered? This does NOT bound the distance between adjacent roots. Search for earlier equivalent inequalities, not just identical constants.
4. Check the compact interval restriction, implicit branch uniqueness and the reversal of spatial orientation in Section 7. There is no global claim about other clusters.
5. For the example on page 8, check the dependence on the fourth Taylor coefficient, without dropping the initial exponential factor.

## Reproduction from the unpacked folder

- python -B check_order.py : compares the exact 64-event run with order_checks.json. Each bracket has a separator across which no root passes. Avoid --record when replaying.
- python -B check_edge_margin.py : compare the printed JSON with edge_margin.json. This uses the discriminant and Taylor positivity, not the integral proof. At each first contact in degrees 4 through 16 a rational test point lies at or to the left of the predicted upper bound. Every Taylor coefficient is positive there, excluding any root at or to its right. Degree 3 is checked separately.
- python -B check_remainder.py : compare the seven printed rows with remainder_checks.json. A positional argument may specify the parent of a vendored flint package. The two internal precisions must give overlapping enclosures.

Checkers concern the models specified in the paper, not actual zeta zeros. The original packet and the private prior-art review are not required to reproduce them.
