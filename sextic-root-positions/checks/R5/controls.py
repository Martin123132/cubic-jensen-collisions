"""Deterministic checks for R5. Gaussian integers and rational brackets only."""
from fractions import Fraction
from math import factorial
from random import Random

rng = Random(419025)
Z, ONE = (0, 0), (1, 0)


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def scale(k, x):
    return k*x[0], k*x[1]


def draw():
    return rng.randint(-4, 4), rng.randint(-4, 4)


def ev(p, x):
    u = Z
    for a in reversed(p):
        u = add(mul(u, x), a)
    return u


def deriv(p):
    return [scale(i, p[i]) for i in range(1, len(p))]


def heat(p, t):
    # Direct exponential coefficients in ascending spatial order.
    out = [Z]*len(p)
    for i, a in enumerate(p):
        for j in range(i//2+1):
            h = factorial(i)//(factorial(i-2*j)*2**j*factorial(j))
            out[i-2*j] = add(out[i-2*j], scale(h, a))
            a = mul(t, a)
    return out


def affine(p, a, c):
    # Coefficients of p(a+cX), using Horner rather than derivatives.
    q = []
    for b in reversed(p):
        q = [add(mul(a, u), mul(c, v)) for u, v in zip(q+[Z], [Z]+q)]
        q[0] = add(q[0], b)
    return q


def column_checks():
    columns = pairs = contacts = 0
    for _ in range(40):
        x, t = draw(), draw()
        j = [ONE, x]
        for i in range(1, 31):
            j.append(add(mul(x, j[i]), scale(i, mul(t, j[i-1]))))
        for m in range(2, 32):
            h = heat([Z]*m+[ONE], t)
            check(ev(h, x) == j[m], "heat column")
            check(ev(deriv(h), x) == scale(m, j[m-1]), "spatial derivative")
            check((ev(h, x) == ev(deriv(h), x) == Z) == (t == x == Z), "isolation")
            columns += 1

    for n in range(2, 21):
        for i in range(12):
            p = [draw() for _ in range(n)] + [ONE]
            s, t, a, c = draw(), draw(), draw(), draw()
            if i == 0:
                c = Z
            lhs = heat(affine(p, a, c), s)
            rhs = affine(heat(p, mul(mul(c, c), s)), a, c)
            check(lhs == rhs, "affine time scale")
            check(heat(heat(p, t), s) == heat(p, add(s, t)), "heat semigroup")
            check(deriv(heat(p, t)) == heat(deriv(p), t), "derivative transport")
            pairs += 1
            # A prescribed contact at the trial time plus a complex offset.
            m = 2 + i % (n-1)
            tail = [Z]*m + p[m:]
            at = affine(tail, scale(-1, a), ONE)
            initial = heat(at, scale(-1, add(t, s)))
            h = heat(heat(initial, t), s)
            check(h == at and ev(h, a) == ev(deriv(h), a) == Z, "shifted contact")
            contacts += 1
    print("Gaussian integer monomial, jet and isolation rows:", columns)
    print("Whole polynomial extension, affine and semigroup rows:", pairs)
    print("Prescribed moving contacts, degrees 2..20:", contacts)


def drop_checks():
    # No collision is preassigned here. Start with 1+x^2+eps*x^(2k).
    # The time bracket uses exact arithmetic; the odd spatial jet is zero.
    brackets = 0
    for k in range(2, 22):
        for b in (2, 10, 30, 70):
            delta = Fraction(1, 2**b)
            for sign in (-1, 1):
                eps = sign*delta / (4*factorial(2*k))
                p = [ONE, Z, ONE]+[Z]*(2*k-3)+[(eps, 0)]
                for side in (-1, 1):
                    t = -1+side*delta
                    h = heat(p, (t, 0))
                    check(h[1] == Z and h[0][1] == 0, "parity or reality")
                    check(2*side*h[0][0] > delta, "strict bracket at degree drop")
                    check(h[-1] == (eps, 0), "higher coefficient lost")
                brackets += 1
    print("Unplanted rational collision brackets, drops by 2..40:", brackets)


def bad_controls():
    rejected = 0
    for n in range(2, 26):
        p = [Z]*n+[ONE]
        a, c, s = (2, 1), (2, -1), (0, 1)
        actual = heat(affine(p, a, c), s)
        for wrong_time in (mul(c, s), scale(2, mul(mul(c, c), s))):
            check(actual != affine(heat(p, wrong_time), a, c), "wrong scale survived")
            rejected += 1
    print("Rejected wrong time weights / heat factors:", rejected)


if __name__ == "__main__":
    column_checks()
    drop_checks()
    bad_controls()
