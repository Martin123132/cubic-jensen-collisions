"""A8 controls: exact polynomial identities and rational isolation, no heat clock."""
from math import factorial
import sympy as s

z, a, b, t, lam = s.symbols("z a b t lam")
Q = s.Rational


def check(test, why):
    if not test:
        raise AssertionError(why)


def coeff(n):
    return sum(
        Q(factorial(n), factorial(i)*factorial(j)*factorial(k)) * z**i * a**j * b**k
        for k in range(n//3+1)
        for j in range((n-3*k)//2+1)
        for i in [n-2*j-3*k])


def operator(n):
    f = out = z**n
    for j in range(1, n//2+2):
        f = s.expand(a*s.diff(f, z, 2) + b*s.diff(f, z, 3))
        out += f / factorial(j)
    check(f == 0 and s.expand(out-coeff(n)) == 0, ("exponential", n))
    if n == 0:
        return
    p = out.subs({a: -t/(2*n), b: -t*lam/(3*n*n)})
    residual = (6*n*t*s.diff(p, t) - 2*n*(n*p-z*s.diff(p, z)) + t*s.diff(p, z, 2))
    check(s.expand(residual) == 0, ("PDE", n))


def real_roots(P):
    intervals = P.intervals(eps=Q(1, 10**15))
    check(P.gcd(P.diff()).degree() == 0, "not simple")
    check(all(k == 1 for box, k in intervals), "repeated real location")
    return [box for box, k in intervals]


def test_pair(n, l, P, D, lo, hi):
    # Work only in the original time variable. Midpoints and all boxes are rational.
    center = (lo+hi)/2
    step = Q(1, 10**5)
    dt = 3*n*step**2
    u, v = center-dt, center+dt
    check(u < lo <= hi < v and u*v > 0 and D.eval(u)*D.eval(v) < 0, "bracket")
    check(D.count_roots(u, v) == 1, "other events")
    pre = s.Poly(P.subs(t, u), z, domain="QQ")
    post = s.Poly(P.subs(t, v), z, domain="QQ")
    xs, ys = real_roots(pre), real_roots(post)
    check(len(ys) == len(xs)+2, "direction")

    # Find the closest pair without using either sign, then test its position.
    gaps = [ys[j+1][0]-ys[j][1] for j in range(len(ys)-1)]
    j = gaps.index(min(gaps))
    check(gaps[j] > 0 and sum(1 for g in gaps if g < 100*step) == 1, "pair not isolated")
    left = l*center > 0
    check(j == (0 if left else len(ys)-2), "wrong edge")
    x0 = (ys[j][0]+ys[j+1][1])/2
    r = 100*step
    check(all(x0+r < xlo if left else xhi < x0-r for xlo, xhi in xs), "before edge")
    check(all(x0-r < yl <= yr < x0+r for yl, yr in ys[j:j+2]), "outside box")
    for f in (pre, post):
        check(f.count_roots(x0-r-r*s.I, x0+r+r*s.I) == 2, "square count")
    # A single upper-half-plane root in the thin strip, and hence its conjugate.
    h1, h2 = Q(99, 100)*step, Q(101, 100)*step
    check(pre.count_roots(x0-r+h1*s.I, x0+r+h2*s.I) == 1, "imaginary half gap")
    # Enclose the signed quotient on both sides, allowing the full time bracket.
    for g1, g2 in [(2*h1, 2*h2), (gaps[j], ys[j+1][1]-ys[j][0])]:
        check(Q(97, 100)*Q(4, 3*n) < g1**2/(hi-u), "rate low")
        check(g2**2/(lo-u) < Q(103, 100)*Q(4, 3*n), "rate high")
    side = "left" if left else "right"
    sign = "+" if center > 0 else "-"
    print(f"n={n:2d} lambda={str(l):>4} t={sign} real={len(xs)}->{len(ys)} {side}")
    return (s.sign(l), s.sign(center)) if xs else None


def negative_controls():
    # Anchor the coefficient to the explicit cubic and challenge the orientation
    # with the other sign at two nonvacuous degree-ten events per lambda.
    for l in (Q(1), -Q(3, 2)):
        m = 3
        f = coeff(m).subs({a: -t/(2*m), b: -t*l/(3*m*m)})
        g = coeff(m).subs({a: -t/(2*m), b: -t*l/(m*m)})
        event = l*l/3
        fac = (z+l/3)**2*(z-2*l/3)
        check(s.expand(f.subs(t, event)-fac) == 0, 'anchor')
        check(s.discriminant(g.subs(t, event), z) != 0, 'wrong normalization accepted')
        check(s.expand(s.discriminant(g, z)-4*t**2*(t-3*l**2)) == 0, 'wrong mutant clock')
        print('cubic', l, 'event', event, 'wrong event', 3*l*l)
        m = 10
        P = coeff(m).subs({a: -t/(2*m), b: -t*l/(3*m*m)})
        D = s.Poly(s.discriminant(P, z), t)
        for i in (1, -1):
            (lo, hi), _ = D.intervals(eps=Q(1,10**17))[i]
            try:
                test_pair(m, -l, P, D, lo, hi)
            except AssertionError as exc:
                check(str(exc) == 'wrong edge', str(exc))
                print('wrong orientation rejected at degree 10 lambda', l, 'time sign', s.sign(lo))
            else:
                raise RuntimeError('wrong orientation accepted')
    print('PASS: six deliberate negative controls rejected.')


def main():
    print("SymPy", s.__version__)
    for n in range(19):
        operator(n)
    print("PASS: two free coefficients and zero tail, n=0..18; symbolic PDE, n=1..18.")
    flags = set()
    count = 0
    for n in (3, 4, 7, 10):
        for l in (Q(1), -Q(3, 2)):
            P = coeff(n).subs({a: -t/(2*n), b: -t*l/(3*n*n)})
            D = s.Poly(s.discriminant(P, z), t, domain="QQ")
            for (lo, hi), mult in D.intervals(eps=Q(1, 10**17)):
                if lo == hi == 0:
                    continue
                check(mult == 1, "multiple time")
                flags.add(test_pair(n, l, P, D, lo, hi))
                count += 1
    flags.discard(None)
    check(len(flags) == 4 and count == 22, (count, flags))
    print("PASS: 22 nonzero events, all four sign combinations with nonvacuous ordering.")
    print("Two rational samples per event; signed gap quotient within 3% on both sides.")
    negative_controls()


if __name__ == "__main__":
    main()
