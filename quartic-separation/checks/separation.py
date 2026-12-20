"""Private Q2 check, independent of the Lean scripts. Run with Python -B and SymPy."""
from math import factorial as fac

import sympy as sp

x, q, r = sp.symbols("x q r")


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def coeff(n):
    return sum(sp.Rational(fac(n), fac(i)*fac(j)*fac(k)*fac(l)*12**k) * x**i*q**j*r**l
               for l in range(n//4 + 1)
               for k in range((n-4*l)//3 + 1)
               for j in range((n-4*l-3*k)//2 + 1)
               for i in [n-4*l-3*k-2*j])


def leading(n):
    # H_j = x H_{j-1} + 2(j-1) H_{j-2} at the scaled endpoint.
    # Res(H_j,H_{j-1}) = (2(j-1))^(j-1) Res(H_{j-1},H_{j-2}).
    return (-2)**(n*(n-1)//2)*sp.prod(j**j for j in range(1, n+1))


def quintic():
    p = 53
    f = x**5 + 20*q*x**3 + 5*x**2 + (60*q**2 + 120*r)*x + 10*q
    check((f - coeff(5)).expand() == 0, "quintic")
    d = sp.discriminant(f, x)
    c = leading(5)
    g, h = q**3+1, q*(q**3+17**3)
    check(c % p != 0, "degree drop")
    check(sp.Poly(d.subs(r, 0) - c*g**2*h, q, modulus=p).is_zero, "heat polynomial")
    check(sp.Poly(f.subs({q:-1, r:0}) - (x*x+5*x+1)**2*(x-10), x, modulus=p).is_zero,
          "double locations")
    # g carries double heats, h the simple ones. At q=-1 the squared
    # location gap is 21. The rotation factors cancel over all three heats.
    factors = [c**18, sp.discriminant(h, q), sp.discriminant(g, q)**4,
               sp.resultant(g, h, q)**4, (16*21)**3]
    expected = int(sp.prod(factors)) % p
    outer = sp.Poly(sp.discriminant(d, q), r, modulus=p)
    first = [int(outer.nth(i)) % p for i in range(7)]
    check(expected == 40 and first == [0]*6+[expected], "leading term")
    print("F_53 product factors:", [int(t) % p for t in factors])
    print("Direct outer coefficients 0..6:", first)


def test_order(poly):
    # Work over Q, independently of root tracking in the formal proof.
    h = sp.Poly(sp.discriminant(poly, q), r)
    check(not h.is_zero, "identically zero discriminant")
    return min(i for (i,) in h.monoms())


def clustered_heats():
    # Synthetic heat roots only. This is not an Appell collision assertion.
    three = (q-1-r)*(q-1+2*r)*(q-1-3*r)
    two = (q+4-2*r)*(q+4+3*r)
    single = q-9-r
    check(test_order(11*three*two*single) == 3*2 + 2*1, "combined orders")
    # Equal first slopes in the last pair make the naive prediction fail.
    tangent = (q+4-2*r)*(q+4-2*r-r**2)
    check(test_order(11*three*tangent*single) == 3*2 + 2*2, "tangent pair")
    print("Synthetic heat clusters (3,2,1): order 8; equal-slope control: order 10.")


if __name__ == "__main__":
    for n in range(2, 11):
        f = coeff(n)
        check(sp.expand(f.diff(q) - f.diff(x, 2)) == 0, ("heat", n))
        check(sp.expand(f.diff(r) - f.diff(x, 4)) == 0, ("quartic", n))
        ode = 16*r*f.diff(x, 4) + f.diff(x, 3) + 8*q*f.diff(x, 2) + 4*x*f.diff(x) - 4*n*f
        check(ode.expand() == 0, ("equation", n))
        d = sp.Poly(sp.discriminant(f, x), q)
        check(d.degree() == n*(n-1)//2 and d.LC() == leading(n), ("degree or leading term", n))
    print("n=2..10: differential identities, degree and exact leading coefficient pass.")
    for n in range(2, 8):
        d = sp.discriminant(coeff(n), x)
        check(test_order(d) == 0, ("complex origin", n))
    print("n=2..7: exact nested discriminants have order 0 over Q.")
    clustered_heats()
    quintic()
