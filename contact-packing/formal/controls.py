"""Finite checks for Theorem A only. Uses the exponential coefficients, not the recurrence."""
from itertools import product
from math import factorial as fac
from time import monotonic

ZERO = (0, 0)
ONE = (1, 0)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def check(p, d, n, cases, deadline):
    # Elements are a + b u with u^2 = d. Never test only prime-field roots.
    require(n < p and pow(d, (p-1)//2, p) == p-1, (p, d, n))
    field = list(product(range(p), repeat=2))

    def add(x, y):
        return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)

    def mul(x, y):
        a, b = x
        c, e = y
        return ((a*c+d*b*e) % p, (a*e+b*c) % p)

    def scale(k, x):
        return (k*x[0] % p, k*x[1] % p)

    def poly(q):
        # n! [w^n] exp(X w + q w^2 + w^3/12)
        coeff = [ZERO]*(n+1)
        power = ONE
        for b in range(n//2+1):
            for c in range((n-2*b)//3+1):
                a = n - 2*b - 3*c
                den = fac(a)*fac(b)*fac(c)*12**c
                coeff[a] = add(coeff[a], scale(fac(n)*pow(den, -1, p), power))
            power = mul(power, q)
        return coeff

    def jets(coeff, x):
        v = v1 = v2 = ZERO
        for a in reversed(coeff):
            v2 = add(mul(x, v2), scale(2, v1))
            v1 = add(mul(x, v1), v)
            v = add(mul(x, v), a)
        return v, v1, v2

    if cases == "quintic":
        exceptional = [q for q in field if mul(mul(q, q), q) == (p-1, 0)]
        require(len(exceptional) == 3, exceptional)
        cases = [(q, 2) for q in exceptional] + [(ZERO, 1), (ONE, 0)]
    elif cases == "small":
        cases = [(q, None) for q in field]
    for q, expect in cases:
        require(monotonic() < deadline, "control timeout")
        coeff = poly(q)
        hits = []
        for x in field:
            v, v1, v2 = jets(coeff, x)
            if v == v1 == ZERO:
                require(v2 != ZERO, ("triple", p, n, q, x))
                hits.append(x)
        k = len(hits)
        require(8*k <= 3*n+(2 if q != ZERO else 0), ("bound", p, n, q, hits))
        if expect is not None:
            require(k == expect, (p, n, q, hits))
            print(f"p={p} n={n} q={q}: {hits}")
        if k == n//2:
            require(p == 53 and n == 5 and q in exceptional, (n, p, q))
            require(not any(b == 0 for _, b in hits), ("base field", q, hits))
            if q == (52, 0):
                require({(a, -b % p) for a,b in hits} == set(hits), "not conjugate")
    print(f"F_{p}^2, u^2={d}: {len(cases)} heats x {p*p} locations")


if __name__ == "__main__":
    deadline = monotonic()+60
    check(5, 2, 4, "small", deadline)
    check(11, 2, 5, [(ZERO, 1)], deadline)
    check(17, 3, 10, [((4, 0), 2)], deadline)
    check(53, 21, 5, "quintic", deadline)
    print("PASS: sampled extension fields only; the all-degree statements are in TheoremA.lean.")
