"""R2: inverse controls adapted from frozen R1; independent exact jet and matching checks."""
import sympy as sp

x, h, t, s = sp.symbols("x h t s")
y = sp.Rational(1, 6)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def heat(f, time=t):
    return sp.expand(sum(sp.diff(f, x, 2*j)*time**j/(2**j*sp.factorial(j))
                         for j in range(4)))


def disc(f):
    return sp.expand(sp.discriminant(heat(f), x))


def same(a, b, label):
    require(sp.expand(a-b) == 0, label)


def coeff(f, v, n):
    return sp.Poly(f, v).nth(n)


def unit_gcd(u, v, var, label):
    p, q = (sp.Poly(f, var, domain=sp.QQ) for f in (u, v))
    require(p.gcd(q).degree() == 0, label)


def simple(u, var, deg, label):
    require(sp.degree(u, var) == deg, label)
    unit_gcd(u, sp.diff(u, var), var, label)


def inverse():
    F = x**5-5*x**3+4*x+1
    grid = [-3, -9*y, -3*y, 3*y, 9*y, 3]
    signs = [F.subs(x, z) for z in grid]
    require(all(a*b < 0 for a, b in zip(signs, signs[1:])), "five real roots")
    unit_gcd(F, -F.subs(x, -x), x, "opposite quintics disjoint")
    P = (x-1)*(x**5-5*h**2*x**3+4*h**4*x+h**5)
    Q = sp.expand(P.subs(x, x+y))
    same(coeff(Q, x, 5), 0, "centering")
    same(coeff(Q, x, 4), -5*h**2-5*y/2, "fixed-slice scaling")
    same(Q-Q.subs(h, -h), 2*h**5*(x-5*y), "source separation")
    print("F signs:", *signs)
    print("Five real, disjoint opposite clusters; centering and b2: PASS")
    D = disc(P)
    same(D, disc(Q), "translation")
    G = heat(F, s)
    same(heat(P, h**2*s).subs(x, h*x), h**5*((h*x-1)*G+h*s*sp.diff(G, x)),
         "spatial heat transport")
    U = disc((1-h*x)*F).subs(t, s)
    same(D.subs(t, h**2*s), h**20*U, "two-scale identity")
    A = disc(F).subs(t, s)
    R = -86400000*(46656*t**5-19440*t**4+3780*t**3-435*t**2+30*t-1)
    B = -500*s**2*(7200*s**5-21600*s**4+25380*s**3-12640*s**2+1652*s+261)
    same(D.subs(h, 0), t**10*R, "outer polynomial")
    for j in (1, 3):
        same(coeff(D, h, j), 0, "outer early odd term")
    same(coeff(D, h, 5), 518400000*t**10, "outer signed fifth")
    same(coeff(U, h, 0), A, "inner degree drop")
    same(coeff(U, h, 1), 0, "inner drift removal")
    same(coeff(U, h, 3), B, "inner signed third")
    simple(R, t, 5, "five outer times")
    simple(A, s, 10, "ten inner times")
    unit_gcd(A, B, s, "every inner leading coefficient survives")
    require(A.subs(s, 0) == 38569 and R.subs(t, 0) == 86400000, "origins")
    print("Outer orders (1,3,5): 0, 0, 518400000*t^10")
    print("A descending:", *sp.Poly(A, s).all_coeffs())
    print("Inner signed cubic:", sp.factor(B))
    print("Exact gcd degrees R/R', A/A', A/B: 0 0 0")
    # Deliberately omit heat's product-rule contribution: order three is lost.
    wrong = sp.discriminant((1-h*x)*G, x)
    same(coeff(wrong, h, 3), 0, "bad product control")
    require(B != 0 and coeff(U, h, 3) != -B, "sign reversal control")
    print("Dropped product-rule term and reversed sign both detected")
    return D, R, U, A, B



def jets(P, T, profile, signed, k):
    """Implicit roots in QQ[T]/(profile), solving to order k+1 on every label."""
    def poly(g):
        return sp.Poly(g, T, domain=sp.QQ)

    m = poly(profile).monic()
    zero, one, seed = map(poly, (0, 1, T))
    terms = sp.Poly(P, h, T, domain=sp.QQ).terms()
    slope = poly(sp.diff(P.subs(h, 0), T)).rem(m)
    inv = slope.invert(m)
    require((inv*slope).rem(m) == one, "all slopes invertible")
    root = [seed] + [zero]*(k+1)

    def residual(l):
        powers = [[one]+[zero]*l]
        for _ in range(sp.degree(P, T)):
            prev = powers[-1]
            powers.append([sum((prev[q-i]*root[i] for i in range(q+1)), zero).rem(m)
                           for q in range(l+1)])
        return sum((powers[j][l-i].mul_ground(c) for (i, j), c in terms if i <= l), zero).rem(m)

    require(residual(0).is_zero, "initial roots")
    for l in range(1, k+2):
        root[l] = (-inv*residual(l)).rem(m)
    for l in range(k+2):
        require(residual(l).is_zero, f"residual at row {l}")
    require(all(root[j].is_zero for j in range(1, k, 2)), "premature signed split")
    expected = (-2*poly(signed)*m_original_slope(profile, T).invert(m)).rem(m)
    actual = 2*root[k]
    require(actual == expected and actual.gcd(m).degree() == 0, "ordered sign")
    for bad in (-expected, expected.mul_ground(sp.Rational(1, 2)), zero):
        require((actual-bad).gcd(m).degree() == 0, "bad signed law survived")
    print(f"{m.degree()} labels: residual vanishes through order {k+1}; signed order {k} PASS")
    print("Reverse, missing factor of two and zero rejected at every label")


def m_original_slope(profile, T):
    # The formula uses the unnormalised derivative, although the quotient modulus is monic.
    return sp.Poly(sp.diff(profile, T), T, domain=sp.QQ)


def geometry():
    from itertools import permutations
    intervals = [(-205,-203), (-80,-78), (-28,-27), (114,116), (195,196)]
    F = lambda z: z**5-5*z**3+4*z+1
    for a, b in intervals:
        require(F(sp.Rational(a, 100))*F(sp.Rational(b, 100)) < 0, "quintic isolation")

    def bounds(i, j):
        a, b = intervals[i]
        c, d = intervals[j]
        return max(0, a+c, -b-d), max(abs(a+c), abs(b+d))

    require(bounds(2, 2) == (54, 56), "price interval")
    require(all(bounds(i, 4-i)[1] < 54 for i in range(5) if i != 2), "reverse pairing")
    count = 0
    for perm in permutations(range(5)):
        lo = max(bounds(i, j)[0] for i, j in enumerate(perm))
        require(lo >= 54 and (perm[2] == 2 or lo > 56), "middle price")
        count += 1
    print(f"Spatial middle-root bound: all {count} permutations PASS")


if __name__ == "__main__":
    D, W, U, A, B = inverse()
    jets(D, t, W, 518400000, 5)
    jets(U, s, A, B, 3)
    geometry()
