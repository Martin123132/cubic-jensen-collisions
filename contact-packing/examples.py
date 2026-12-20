"""Exact controls for RC1's examples and comparisons, independent of the Lean build."""
from math import factorial as fac

import sympy as sp

x, q = sp.symbols("x q")


def P(n, heat):
    """Extract coefficients directly, without the Appell recurrence."""
    return sum(
        sp.Rational(fac(n), fac(i) * fac(j) * 12**j * fac(n - 2*i - 3*j))
        * heat**i * x**(n - 2*i - 3*j)
        for j in range(n//3 + 1) for i in range((n - 3*j)//2 + 1)
    )


def reduce_mod(expr, p):
    terms = sp.Poly(expr, x, domain=sp.QQ).terms()
    return sp.Poly.from_dict({
        k: int(c.p) * pow(int(c.q), -1, p) % p for k, c in terms
    }, x, modulus=p)


def show_examples():
    f = reduce_mod(P(10, 4), 17)
    assert f.gcd(f.diff()) == reduce_mod((x + 4)*(x + 3), 17)
    print("PASS: degree 10 over F_17, contacts 13 and 14.")

    f = reduce_mod(P(5, -1), 53)
    h = reduce_mod(x**2 + 5*x + 1, 53)
    assert f == h**2 * reduce_mod(x - 10, 53)
    assert f.gcd(f.diff()) == h and h.is_irreducible
    assert pow(21, 26, 53) == 52
    print("PASS: degree 5 over F_53, two contacts of extension degree 2.")

    rational = sp.Poly(P(11, 0), x, domain=sp.QQ)
    assert rational.gcd(rational.diff()) == sp.Poly(x, x, domain=sp.QQ)
    f = reduce_mod(rational.as_expr(), 31)
    h = reduce_mod(x**3 - 9, 31)
    assert f == h**2 * reduce_mod(x**2*(x**3 - 8), 31)
    g = f.gcd(f.diff())
    assert g == h * reduce_mod(x, 31) and g.is_sqf
    assert h.is_irreducible and pow(9, 10, 31) == 5
    print("PASS: degree 11, one contact over Q-bar; four over F_31-bar (degrees 1 and 3).")


def quintic_identity():
    f, g = P(5, q), P(4, q)
    assert sp.expand(sp.diff(f, x) - 5*g) == 0
    u = 384*q**3 + 13
    R = (384*q**3 + 9)*x**2 - 192*q**2*x + 2304*q**4 + 126*q
    S = -(3072*q**4 + 72*q)*x + 384*q**3 - 27
    obstruction = ((192*q**3 + 4)*u - 106)*x + 72*q**2*u
    assert sp.expand(R*(f-x*g) + S*g - obstruction) == 0
    sequence = sp.subresultants(f, g, x)
    assert sp.degree(sequence[-2], x) == 1
    assert sp.expand(sequence[-2] - obstruction) == 0
    print("PASS: equation (7) and the first subresultant agree over Z[q].")


def refinement():
    # Under n -> n+24 both integer caps increase by 9, preserving K modulo 3.
    different = []
    for n in range(24, 48):
        k = (3*n + 2)//8
        if 8*k > 3*n and k % 3 == int(n % 3 == 2):
            different.append(n % 24)
    assert different == [2]
    print("PASS: after symmetry, the two caps differ only for n = 2 mod 24.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization; assertions are required.")
    show_examples()
    quintic_identity()
    refinement()
