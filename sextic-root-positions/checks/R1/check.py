"""R1: exact characteristic-zero checks on the two sextic paths."""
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


def forward():
    V = heat(x**6, -1)
    same(V, x**6-15*x**4+45*x**2-15, "Hermite")
    require(sp.Poly(V, x).count_roots(-4, 4) == 6, "six real Hermite zeros")
    unit_gcd(V, sp.diff(V, x), x, "simple Hermite zeros")
    for c in (1, 2):
        P = V+c*h**6*(1+x)
        W = x**6+c*(1+h*x)
        same(heat(P, 1+h**2*s).subs(x, h*x), h**6*heat(W, s), "forward scaling")
        D = disc(W)
        same(disc(P).subs(t, 1+h**2*s), h**30*D.subs(t, s), "forward times")
        same(D.subs(h, 0), -46656*(15*t**3+c)*(2400*t**6-80*c*t**3-c**2)**2,
             "collapse record")
        simple(D.subs(h, 1), t, 15, "squarefree away from finitely many h")
        require(sp.Poly(D.subs(h, 0), t).gcd(
            sp.Poly(sp.diff(D, t).subs(h, 0), t)).degree() == 6, "repetition control")
        for sign in (1, -1):
            same(sp.expand(P.subs(x, sign*x)-V), c*h**6*(1+sign*x), "reflection")
        print("Forward c =", c, "heat and record scaling PASS; gcd degrees h=0,1: 6 0")
    require(2+sp.sqrt(10) < 8, "limiting radius")
    print("Hermite simple real roots, fixed b2 and limiting radii: PASS")


if __name__ == "__main__":
    inverse()
    forward()
