"""R1 stress tests: exact Rouche certificates; approximations propose centres only."""
from math import comb, isqrt
from itertools import combinations
from fractions import Fraction
import mpmath as mp
import sympy as sp
from check import x, h, t, s, heat, disc, require

Q = 10**36
mp.mp.dps = 65


def enclosure(a, b, low):
    # Coefficients of Q^n p((a+ib+2w)/Q). Test |w|=1, linear dominance.
    n = len(low)-1
    power = [(1, 0)]
    for _ in range(n):
        u, v = power[-1]
        power.append((u*a-v*b, v*a+u*b))
    norms = []
    for k in range(n+1):
        r = i = 0
        for j in range(k, n+1):
            c = low[j]*comb(j, k)*2**k*Q**(n-j)
            u, v = power[j-k]
            r += c*u
            i += c*v
        norms.append(r*r+i*i)
    return isqrt(norms[1]) > sum(isqrt(v)+1 for k, v in enumerate(norms) if k != 1)


def cost(a, b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2


def isolate(f, var, real=False):
    _, g = sp.Poly(f, var).clear_denoms(convert=True)
    coeffs = [int(c) for c in g.all_coeffs()]
    approx = mp.polyroots(coeffs, maxsteps=450, extraprec=400)
    pts = [(int(mp.nint(Q*mp.re(z))), int(mp.nint(Q*mp.im(z)))) for z in approx]
    require(len(pts) == g.degree(), "degree")
    if real:
        # Conjugation fixes each single-root disc on the real axis.
        require(all(b == 0 for a, b in pts), "nonreal source")
    require(all(cost(a, b) > 16 for a, b in combinations(pts, 2)), "overlapping discs")
    require(all(enclosure(a, b, coeffs[::-1]) for a, b in pts), "uncertified disc")
    return pts


def best(U, V):
    # Integer squared bottleneck cost, with no information about expected groups.
    n = len(U)
    table = [[cost(a, b) for b in V] for a in U]
    for cap in sorted({w for row in table for w in row}):
        owners = {}
        def visit(i, seen):
            for j in range(n):
                if j in seen or table[i][j] > cap:
                    continue
                seen.add(j)
                if j not in owners or visit(owners[j], seen):
                    owners[j] = i
                    return True
            return False
        if all(visit(i, set()) for i in range(n)):
            return cap
    raise ArithmeticError("no full matching")


def bracket(v, scale):
    # Every edge changes by at most 4/Q. This bounds the optimum as well.
    a = isqrt(v)
    lo = Fraction((a-4)*scale, Q)
    hi = Fraction((a+5)*scale, Q)
    require(lo > 0, "indeterminate lower endpoint")
    return str((10**7*lo).__floor__()) + ".." + str((10**7*hi).__ceil__())


def test_pairs():
    for k in [16, 64, 256]:
        r = sp.Rational(1, k)
        f = (x-1)*(x**5-5*h**2*x**3+4*h**4*x+h**5)
        sources = [f.subs({x: x+sp.Rational(1, 6), h: e*r}) for e in (1, -1)]
        times = [disc(p) for p in sources]
        V = heat(x**6, -1)
        fwd = [V+c*r**6*(1+x) for c in (1, 2)]
        scaled = [disc(x**6+c*(1+r*x)) for c in (1, 2)]
        for c in range(2):
            require(sp.expand(disc(fwd[c]).subs(t, 1+r*r*t)-r**30*scaled[c]) == 0,
                    "time rescaling")
        for tag, roots, records, sd, st in (
                ("inverse", sources, times, k, k**5),
                ("forward", fwd, scaled, k**6, 1)):
            U, W = [isolate(f, x, real=True) for f in roots]
            pos = best(U, W)
            neg = best(U, [(-a, -b) for a, b in W])
            if tag == "inverse":
                require(isqrt(pos)+9 < isqrt(neg), "reflection not rejected")
            a, b = [isolate(g, t) for g in records]
            if tag == "inverse":
                for row in (a, b):
                    require(sum(cost(z, (0, 0)) < (Q//100-2)**2 for z in row) == 10,
                            "inner count")
                    require(sum(cost(z, (0, 0)) > (Q//100+2)**2 for z in row) == 5,
                            "outer count")
            print(tag, k, bracket(min(pos, neg), sd), bracket(best(a, b), st))
    print("252 disjoint single-root discs (within each list); 18 full matchings")


def test_degree_drop():
    # Lower-degree limit H_(-1) x^m has a collision of order choose(m,2) at t=1.
    for n in range(3, 7):
        for m in range(2, n):
            E = heat(x**m, -1)+h*x**n
            a = sp.Poly(disc(E).subs(t, 1+s), h, s).terms()
            j = min(i for (i, l), c in a)
            k = m*(m-1)//2
            require([l for (i, l), c in a if i == j] == [k], "wrong time order")
            lead = sum(abs(c)*sp.Rational(1, 2)**l for (i, l), c in a if i == j)
            tail = sum(abs(c)*sp.Rational(1, 2)**l*sp.Rational(1, 10**6)**(i-j)
                       for (i, l), c in a if i > j)
            require(1000*tail < lead, "Rouche margin")
            print("degree", n, "to", m, "remove h^"+str(j), "inside count", k)
    print("All ten time-circle tests PASS for 0 < |h| <= 10^-6; tail < leading/1000")


if __name__ == "__main__":
    print("h=1/k. Columns: path k scaled_d scaled_T, intervals in units of 10^-7")
    print("inverse: d/h, T/h^5 before dilation; forward: d/h^6, T/h^2")
    test_pairs()
    test_degree_drop()
