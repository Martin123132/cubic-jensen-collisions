"""Exact controls for Q3L. SymPy only. No dependence on the Lean transcript."""
from math import factorial
import sympy as S


a, x, q, r, s = S.symbols("a x q r s")
Q = S.QQ


def check(truth, message):
    if not truth:
        raise ArithmeticError(message)


def exponential(n):
    return sum(S.Rational(factorial(n), factorial(i)*factorial(j)*factorial(k)*
                          factorial(l)*12**k)*x**i*q**j*r**l
               for l in range(n//4+1) for k in range((n-4*l)//3+1)
               for j in range((n-4*l-3*k)//2+1)
               for i in [n-4*l-3*k-2*j])


def locus(n, F):
    # Solve two of the three spatial equations first, keeping denominators.
    d1 = F.diff(x).subs(x, a)
    d2 = F.diff(x, 2).subs(x, a)
    if n < 6:
        v = S.solve(d2, q)[0]
        eq = F.subs({q: v, x: a})
        if n == 4:
            w = S.solve(eq, r)[0]
            eq = d1.subs(q, v)
        else:
            w = S.solve(d1.subs(q, v), r)[0]
            eq = eq.subs(r, w)
    else:
        v = S.solve(d1-a*d2, q)[0]
        w = S.solve(d2.subs(q, v), r)[0]
        eq = F.subs({q: v, r: w, x: a})
    return S.Poly(S.cancel(eq).as_numer_denom()[0], a, domain=Q).monic(), v, w


def algebraic_test(n, count):
    F = exponential(n)
    M, v0, w0 = locus(n, F)
    check(M.degree() == count and M.is_sqf, "location polynomial")
    A = lambda f: S.Poly(f, a, domain=Q)
    one, zero = A(1), A(0)

    # Arithmetic in Q[a]/M. Every denominator used must be a unit at all the
    # represented locations, even if M is reducible.
    def inv(f):
        check(f.gcd(M).degree() == 0, "nonunit pivot")
        return S.invert(f, M)

    def reduce(f):
        u, d = S.cancel(f).as_numer_denom()
        return (A(u)*inv(A(d))).rem(M)

    v, w = reduce(v0), reduce(w0)

    def power(b, k):
        out = one
        while k:
            if k % 2:
                out = (out*b).rem(M)
            b = (b*b).rem(M)
            k //= 2
        return out

    def value(P, point):
        out = zero
        for c in reversed(P):
            out = (out*point+c).rem(M)
        return out

    def translate(P, point):
        # Low to high coefficients in the translated coordinate.
        out = []
        for c in reversed(P):
            out = [((out[i] if i < len(out) else zero)*point +
                    (out[i-1] if i else c)).rem(M) for i in range(len(out)+1)]
        return out

    def derivative(P):
        return [i*c for i, c in enumerate(P) if i]

    def resultant(P, H):
        m, k = len(P)-1, len(H)-1
        if k == 0:
            return power(H[0], m)
        leadinv = inv(H[-1])
        rem = P.copy()
        while len(rem) > k:
            j = len(rem)-1-k
            c = (rem[-1]*leadinv).rem(M)
            for i, b in enumerate(H):
                rem[i+j] = (rem[i+j]-c*b).rem(M)
            while rem and rem[-1].is_zero:
                rem.pop()
        if not rem:
            return zero
        return ((-1)**(m*k)*power(H[-1], m-len(rem)+1)*resultant(H, rem)).rem(M)

    def discr(P):
        d = len(P)-1
        return ((-1)**(d*(d-1)//2)*resultant(P, derivative(P))*inv(P[-1])).rem(M)

    def specialize(poly):
        return [value([A(b) for b in reversed(S.Poly(c, r).all_coeffs())], w)
                for c in reversed(poly.all_coeffs())]

    D = S.discriminant(F, x)
    B = S.discriminant(D, q)
    # Direct outer Taylor coefficient, computed before any specialization.
    B0 = [A(b) for b in reversed(S.Poly(B, r).all_coeffs())]
    direct = translate(B0, w)
    check(all(c.is_zero for c in direct[:4]), "outer order too low")
    fx = [value(specialize(S.Poly(c, q)), v) for c in reversed(S.Poly(F, x).all_coeffs())]
    spatial = translate(fx, A(a))
    check(all(c.is_zero for c in spatial[:3]), "not a spatial triple")
    inv(spatial[3])
    inv(discr(spatial[3:]))
    heat = translate(specialize(S.Poly(D, q)), v)
    check(all(c.is_zero for c in heat[:3]), "not a heat triple")
    tail = heat[3:]
    inv(tail[0])
    C = -9*inv(2048*power(w, 2))
    local = -27*power(C, 2)
    predicted = (local*discr(tail)*power(tail[0], 6)).rem(M)
    inv(predicted)
    check(direct[4] == predicted, "signed coefficient mismatch")
    check(direct[4] != -predicted, "opposite sign control")
    check(direct[4] != (local*discr(tail)*power(tail[0], 3)).rem(M), "wrong power control")
    print(f"Degree {n}: {count} exact triple locations; signed full coefficient matched.")


def synthetic():
    # Includes nonmonic tails of odd/even degree, with and without extra collisions.
    cubic = (q-3)**3-7*s**2
    for tail, order in ((5*q+1, 4), (2*q**2+3*q-1, 4), ((q-1)**2-s, 5),
                        (3*((q-1)**2-s**2), 6), ((q-1)**3+5*s**2, 8)):
        p = S.Poly(S.discriminant(cubic*tail, q), s)
        g = tail.subs(s, 0)
        expected = -27*7**2*S.discriminant(g, q)*g.subs(q, 3)**6
        check(p.nth(4) == expected, "planted coefficient")
        check((expected == 0) == (order > 4), "zero case")
        check(min(i for (i,) in p.monoms()) == order, "planted order")
        residual = S.Poly(S.discriminant(tail, q), s)
        j = min(i for (i,) in residual.monoms())
        prefactor = -27*7**2*g.subs(q, 3)**6
        check(order == 4+j and p.nth(order) == prefactor*residual.nth(j) != 0,
              "moving residual leading coefficient")
        print(f"Planted order {order}: fourth {p.nth(4)}, residual order {j}, "
              f"residual lead {residual.nth(j)}, full lead {p.nth(order)}.")


if __name__ == "__main__":
    synthetic()
    for n, count in ((4, 3), (5, 6), (6, 15)):
        algebraic_test(n, count)
