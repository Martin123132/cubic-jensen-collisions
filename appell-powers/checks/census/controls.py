"""Independent exact checks for A7. No Lean sources or transcripts are read."""
from math import factorial
import sympy as s

z, q, t = s.symbols("z q t")
Q = s.Rational


def check(value, message):
    if not value:
        raise AssertionError(message)


def family(n, quad, cube):
    # Multinomial extraction from exp(z*w + quad*w**2 + cube*w**3).
    return s.expand(sum(
        Q(factorial(n), factorial(i)*factorial(j)*factorial(k)) *
        z**i * quad**j * cube**k
        for k in range(n//3+1)
        for j in range((n-3*k)//2+1)
        for i in [n-3*k-2*j]))


def disc(f, y):
    return s.Poly(s.discriminant(f, z), y, domain="QQ")


def strip(poly, origin):
    check(not poly.is_zero, "identically zero discriminant")
    x, = poly.gens
    red = poly.exquo(s.Poly(x**origin, x, domain="QQ"))
    check(red.eval(0) != 0, "incorrect origin multiplicity")
    return red


def signs(red):
    # The origin has already been removed, so endpoint inclusion is harmless.
    return int(red.count_roots(-s.oo, 0)), int(red.count_roots(0, s.oo))


def check_degree(n):
    m = n*(n-1)
    delta = int(n%3 == 2)
    k = n//3
    j = n//2-k-delta
    f = family(n, q, Q(1, 12))
    d = disc(f, q)
    reduced = strip(d, delta)
    check(signs(reduced) == (k, j), (n, "heat"))
    check(d.gcd(d.diff()).count_roots() == 0, (n, "repeated real heat"))
    for h in [-10, -1, -Q(1,5), -Q(1,20), 0, Q(1,20), Q(1,5), 1, 10]:
        at = int(d.eval(h) == 0)
        before = int(d.count_roots(-s.oo, h)) - at
        r = s.Poly(f.subs(q, h), z, domain="QQ")
        distinct = int(r.sqf_part().count_roots())
        check(distinct + at + 2*before == n, (n, h, "running count"))

    for lam in [Q(1), -Q(3,2)]:
        p = family(n, -t/(2*n), -t*lam/(3*n*n))
        pd = disc(p, t)
        rem = strip(pd, (m+2)//3)
        check(pd.degree() == m//2 and rem.degree() == m//6, (n, lam, "degree"))
        check(signs(rem) == (j, k), (n, lam, "power signs"))
        check(rem.gcd(rem.diff()).count_roots() == 0, (n, lam, "multiple real power"))
        b, time = 8*lam*q/n, -128*lam**2*q**3/n
        check(s.expand(p.subs({t: time, z: b*z}) - b**n*f) == 0, (n, lam, "scaling"))
        check(s.expand(pd.as_expr().subs(t, time) - b**m*d.as_expr()) == 0,
              (n, lam, "discriminant clock"))
        if n == 3:
            check(s.expand(pd.as_expr() - 4*t**2*(t-lam**2/3)) == 0, "cubic anchor")
    unperturbed = disc(family(n, -t/(2*n), 0), t)
    check(strip(unperturbed, m//2).degree() == 0, (n, "zero lambda"))
    print(f"{n:2d}    {k:2d} {delta:2d} {j:2d}      {j:2d} {k:2d}        {(m+2)//3:3d}    {m//6:3d}")


def main():
    print("SymPy", s.__version__)
    # SymPy and Mathlib need not share the constant-polynomial convention.
    check(family(0, q, Q(1,12)) == 1 and family(1, q, Q(1,12)) == z, "initial")
    check(disc(z, q).as_expr() == 1, "linear")
    print(" m    q- q0 q+      t- t+       ord0    degR")
    for n in range(2, 15):
        check_degree(n)
    print("PASS: degrees 2..14; 117 running samples; 26 signed nonzero-lambda clocks; 13 zero-lambda controls.")
    print("Degrees 0 and 1: initial polynomials checked. Constant discriminant convention left to Lean.")


if __name__ == "__main__":
    main()
