"""Finite checks independent of the Lean recurrence and Hensel argument."""
from math import factorial as fac

import sympy as sp

x, q = sp.symbols("x q")


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def family(n):
    # n! times the nth coefficient of exp(x*t + q*t^2 + t^3/12).
    return sum(
        sp.Rational(fac(n), fac(i)*fac(j)*fac(k)*12**k)*x**i*q**j
        for k in range(n//3+1)
        for j in range((n-3*k)//2+1)
        for i in [n-3*k-2*j]
    )


def principal(a, b, j):
    # Principal subresultant, specialized with both leading degrees retained.
    m, n = sp.degree(a, x), sp.degree(b, x)
    size = int(m+n-2*j)
    rows = []
    for f, copies in ((a, n-j), (b, m-j)):
        coeffs = sp.Poly(f, x).all_coeffs()
        for i in range(copies):
            # Keep the highest size coefficients (drop columns below x^j).
            rows.append(([0]*i + coeffs + [0]*size)[:size])
    check(len(rows) == size and all(len(row) == size for row in rows), ("rows", m, j))
    return sp.Matrix(rows).det(method="domain-ge")


def over_complex(n):
    f = family(n)
    g = f.diff(x)
    h = f.diff(x, 2)
    check(sp.expand(f.diff(q)-h) == 0, ("normalization", n))
    d = sp.Poly(sp.discriminant(f, x), q, domain=sp.QQ)
    check(d.degree() == n*(n-1)//2, ("degree", n))
    check(d.gcd(d.diff()).degree() == 0, ("orders", n))
    p1 = sp.Poly(principal(f, g, 1), q, domain=sp.QQ)
    check(p1.gcd(d).degree() == 0, ("gcd must have degree one on the heat locus", n))
    # Only at real/complex heat roots does the resultant vanish. The nonzero
    # first principal minor rules out either two doubles or one triple there.
    real = int(d.count_roots(-sp.oo, sp.oo))
    check(real == n//2, ("real census", n))
    return d.degree(), real


def simultaneous():
    # Outside the theorem's characteristic; a positive test for multiplicity > 1.
    f = family(5)
    g = f.diff(x)
    mod = lambda h: sp.Poly(h, q, modulus=53)
    d = mod(sp.discriminant(f, x))
    b = mod(q**3 + 1)
    check(d.degree() == 10 and d.gcd(d.diff()) == b, "three order-two heats")
    check(b.gcd(b.diff()).degree() == 0, "distinct rotations")
    check(mod(principal(f, g, 1)).gcd(d) == b, "first minor")
    check(mod(principal(f, g, 2)).gcd(b).degree() == 0, "second minor")
    # At -1 both double locations are nonrational. Cubic rotation gives the rest.
    h = x**2 + 5*x + 1
    check(sp.Poly(f.subs(q, -1) - h**2*(x-10), x, modulus=53).is_zero, "factorization")
    check(sp.legendre_symbol(21, 53) == -1, "nonsplit")


def planted():
    # Auxiliary heat flows, NOT the cubic Appell seed. Use q=i+t, so
    # shifting the parameter is exact and no complex roots are rounded.
    t = sp.Symbol("t")
    for k in (2, 3, 4):
        g = sp.prod(x-a for a in (0, 1, 4, 10)[:k])
        f = sp.expand(g**2 * (x+2))
        flow = sum(f.diff(x, 2*j)*t**j/fac(j) for j in range(k+1))
        check(sp.expand(flow.diff(t)-flow.diff(x, 2)) == 0, ("heat flow", k))
        check(sp.gcd(f, f.diff(x)) == sp.expand(g), ("gcd", k))
        check(sp.gcd(g, f.diff(x, 2)) == 1, ("no triple", k))
        d = sp.Poly(sp.discriminant(flow, x), t, domain=sp.ZZ)
        check(not d.is_zero and min(i for i, in d.monoms()) == k, ("order at i", k))


def failed_hypotheses():
    # Reparametrization can turn a single ordinary contact into order two.
    f = x**2 + q**2
    check(sp.discriminant(f, x) == -4*q**2 and f.subs(q, 0) == x**2, "tangency")
    # Even the heat identity does not by itself exclude a triple point.
    f = x**3 + 6*q*x
    check(f.diff(q) == f.diff(x, 2) and f.subs(q, 0) == x**3, "triple")
    check(sp.discriminant(f, x) == -864*q**3, "triple order")


if __name__ == "__main__":
    data = [over_complex(n) for n in range(2, 15)]
    total, real = map(sum, zip(*data))
    print(f"n=2..14: {total} heat roots ({real} real, {total-real} nonreal).")
    print("Each has order one and a single double location by principal subresultants.")
    simultaneous()
    print("External control n=5, p=53: three order-two heats with gcd degree two.")
    planted()
    print("Auxiliary characteristic-zero heat flows: orders 2, 3, 4 at q=i.")
    failed_hypotheses()
    print("Both negative controls distinguished: lost transversality and a triple point.")
    print("PASS")
