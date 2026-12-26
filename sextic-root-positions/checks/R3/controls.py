"""R3: exact rational sextics and integer disk tests. No Lean output is read."""
from math import comb, isqrt
from fractions import Fraction as Fr

import mpmath as mp
import sympy as sp

x, t = sp.symbols("x t")
GRID, RAD = 10**52, 10**10


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def record(p):
    heat = sum(sp.diff(p, x, 2*j)*t**j/(2**j*sp.factorial(j)) for j in range(4))
    return sp.Poly(sp.discriminant(heat, x), t, domain=sp.QQ)


def sextic(h, r):
    y, k = x+r/6, h*r
    return sp.expand((y-r)*(y**5-5*k**2*y**3+4*k**4*y+k**5))


def mul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[1]*b[0]+a[0]*b[1])


def taylor(coeff, z):
    # Taylor coefficients of GRID^n P((z+w)/GRID) in Z[i].
    n = len(coeff)-1
    powers = [(1, 0)]
    for _ in range(n):
        powers.append(mul(powers[-1], z))
    for k in range(n+1):
        re, im = 0, 0
        for j in range(k, n+1):
            scale = coeff[j]*comb(j, k)*GRID**(n-j)
            a, b = powers[j-k]
            re += scale*a
            im += scale*b
        yield re, im


def integer_disk(coeff, z):
    terms = list(taylor(coeff, z))
    lower = max(map(abs, terms[1]))*RAD
    other = sum((abs(re)+abs(im))*RAD**k for k,(re,im) in enumerate(terms) if k != 1)
    return lower > other


def floor_dist(z, w):
    return isqrt((z[0]-w[0])**2 + (z[1]-w[1])**2)


def certify(P, guesses):
    n = P.degree()
    coeff = list(map(int, reversed(P.clear_denoms(convert=True)[1].all_coeffs())))
    pts = []
    for seed in guesses:
        z = seed
        for _ in range(24):
            y, g = mp.mpc(0), mp.mpc(0)
            for c in reversed(coeff):
                y, g = y*z+c, g*z+y
            z -= y/g
        pt = (int(mp.nint(z.real*GRID)), int(mp.nint(z.imag*GRID)))
        require(integer_disk(coeff, pt), "linear term does not dominate")
        require(all(floor_dist(pt, w) > 2*RAD for w in pts), "overlapping disks")
        pts.append(pt)
    require(len(pts) == n, "incomplete spectrum")
    return pts


def price_interval(P, Q):
    # Every interval uses both disk radii and the integer square-root rounding.
    dist = [[floor_dist(z, w) for w in Q] for z in P]
    require(all(v > 2*RAD for row in dist for v in row), "shared time not excluded")
    peak = max(row[i] for i, row in enumerate(dist))
    wrong = min(v for i, row in enumerate(dist) for j, v in enumerate(row) if i != j)
    require(wrong-2*RAD > peak+1+2*RAD, "cheaper permutation not excluded")
    return Fr(peak-2*RAD, GRID), Fr(peak+1+2*RAD, GRID)


def quintic(z):
    return z**5-5*z**3+4*z+1


def spatial_price():
    brackets = [(-205,-203), (-80,-78), (-28,-27), (114,116), (195,196)]
    roots = []
    for a,b in brackets:
        lo, hi = Fr(a, 100), Fr(b, 100)
        require(quintic(lo)*quintic(hi) < 0, "root bracket")
        for _ in range(128):
            mid = (lo+hi)/2
            if quintic(lo)*quintic(mid) <= 0:
                hi = mid
            else:
                lo = mid
        roots.append((lo, hi))
    lo, hi = -2*roots[2][1], -2*roots[2][0]
    for i, (a,b) in enumerate(roots):
        if i != 2:
            u,v = roots[4-i]
            require(max(abs(a+u), abs(b+v)) < lo, "reverse partner")
            require(max(a+roots[2][0], -b-roots[2][1]) > hi, "middle partner")
    return lo,hi


def seeds(poly):
    return [mp.mpc(str(sp.re(z)), str(sp.im(z)))
            for z in sp.nroots(poly, n=65, maxsteps=300)]


def decimal_interval(lo, hi, digits=11):
    def render(i):
        q,r = divmod(i, 10**digits)
        return f"{q}.{r:0{digits}d}"
    return "["+render(int(lo*10**digits))+", "+render(int(hi*10**digits)+1)+"]"


def modulus(P, z):
    # Every point in the certified disk, including the unknown exact limiting root.
    den, p = P.clear_denoms(convert=True)
    vals = list(taylor(list(map(int, reversed(p.all_coeffs()))), z))
    size = int(den)*GRID**(len(vals)-1)
    if len(vals) == 1:
        require(vals[0][1] == 0 and vals[0][0] != 0 and size > 0, "constant price")
        return (Fr(abs(vals[0][0]), size),)*2
    c = floor_dist(vals[0], (0,0))
    err = sum((abs(re)+abs(im))*RAD**k for k,(re,im) in enumerate(vals) if k)
    require(c > err and size > 0, "price or slope may vanish")
    return Fr(c-err, size), Fr(c+err+1, size)


def limiting_price(P, numer, guesses):
    intervals = []
    pts = certify(P, guesses)
    for pt in pts:
        a,b = modulus(numer,pt)
        c,d = modulus(P.diff(),pt)
        intervals.append((a/d,b/c))
    if P.degree() == 5:
        # Each disk contains one root, so an exactly real centre forces a real root.
        real = [i for i,z in enumerate(pts) if z[1] == 0]
        require(len(real) == 1 and all(y == 0 or abs(y)>RAD for x,y in pts), "real branch")
        i = real[0]
        others = max(b for j,(_,b) in enumerate(intervals) if i != j)
        require(others < Fr(277,100) < 4 < intervals[i][0], "outer maximum")
        x0 = pts[i][0]
        print("Unique real W root:", decimal_interval(Fr(x0-RAD,GRID),Fr(x0+RAD,GRID),15))
        print("All four other outer magnitudes < 2.77: PASS")
    return max(a for a,_ in intervals),max(b for _,b in intervals)


def limit_check(W, A, outer, inner, g0, g1):
    # Derive the two odd coefficients from the translated sextic without
    # calling the Lean row formulas. For B use h^(-20) D(h,h^2 t).
    H = sp.Symbol("H")
    p = sextic(H, sp.Integer(1))
    flow = sum(sp.diff(p, x, 2*j)*t**j/(2**j*sp.factorial(j)) for j in range(4))
    raw = sp.discriminant(flow,x).expand()
    rescaled = sp.cancel(raw.subs(t,H**2*t)/H**20).expand()
    require(raw.subs(H,0) == (t**10*W.as_expr()).expand(), "outer chart")
    require(rescaled.subs(H,0) == A.as_expr(), "inner chart")
    outer_num = sp.Poly(sp.cancel(-2*raw.coeff(H,5)/t**10),t,domain=sp.QQ)
    inner_num = sp.Poly(-2*rescaled.coeff(H,3),t,domain=sp.QQ)
    require(outer_num.degree()==0 and inner_num.degree()==7, "signed orders")
    wo = limiting_price(W,outer_num,outer)
    ai = limiting_price(A,inner_num,inner)
    require(ai[1] < Fr(111,100) < wo[0], "inner competitor")
    low,high = max(wo[0],ai[0]),max(wo[1],ai[1])
    require(len(outer)==5 and len(inner)==10 and high-low < Fr(1,10**25), "price precision")
    print("Maximum |price|, outer:", decimal_interval(*wo, digits=15))
    print("Maximum |price|, inner:", decimal_interval(*ai, digits=15))
    print("Limit T/d^5, original:",decimal_interval(low/g1**5, high/g0**5, digits=15))
    print("Limit T/d^5, fixed:",decimal_interval(low/(216*g1**5), high/(216*g0**5), digits=15))


def main():
    mp.mp.dps = 115
    W = record(x**5*(x-1)).exquo(sp.Poly(t**10,t,domain=sp.QQ))
    A = record(quintic(x))
    outer,inner = seeds(W),seeds(A)
    g0,g1 = spatial_price()
    print("Spatial multiplier:",decimal_interval(g0,g1))
    limit_check(W,A,outer,inner,g0,g1)
    for q in (8,16,32,64,128,256):
        h = sp.Rational(2*q, 12*q*q-1)
        r = sp.Rational(6*(12*q*q-1), 12*q*q+1)
        require(r**2*(1+12*h*h) == 36 and 0 < r < 6 and 0 < h < sp.Rational(1,5),
                "common dilation")
        guesses = [v*mp.mpf(str(r))**2 for v in outer]
        guesses += [u*mp.mpf(str(r*h))**2 for u in inner]
        pairs, specs = [], []
        for sign in (1,-1):
            f = sextic(sign*h,r)
            P = sp.Poly(f,x,domain=sp.QQ)
            require(P.degree()==6 and P.LC()==1 and P.nth(5)==0 and P.nth(4)==-15,
                    "wrong slice")
            require(P.count_roots(-5,5)==6 and P.gcd(P.diff()).degree()==0,
                    "real distinct bounded roots")
            F, F0 = record(f), record(sextic(sign*h,sp.Integer(1)))
            require(F.degree()==15 and F.gcd(F.diff()).degree()==0, "repeated time")
            require(all(F.nth(i) == r**(30-2*i)*F0.nth(i) for i in range(16)),
                    "coefficient weight")
            require(any(F.nth(i) != r**(15-i)*F0.nth(i) for i in range(16)),
                    "linear time rescaling went undetected")
            pairs.append(certify(F,guesses))
            specs.append(F)
        require(specs[0].gcd(specs[1]).degree()==0, "common time")
        d0,d1 = g0*Fr(r*h),g1*Fr(r*h)
        require(d1 < Fr(r)*(Fr(2,3)-3*Fr(h)), "reflection or isolated-root shortcut")
        t0,t1 = price_interval(*pairs)
        ratio = t0/d1**5,t1/d0**5
        require(Fr(1,4)<ratio[0]<ratio[1]<Fr(1,2), "T/d^5 outside control range")
        print(f"h={h}, factor={r}, T/d^5 in {decimal_interval(*ratio)}")
    print("12 exact real sextics; 192 weights; 180 time disks; 1260 wrong timing edges: PASS")
    print("All 12 linear-clock negative controls rejected")


if __name__ == "__main__":
    main()
