"""Q3 exact arithmetic controls. No floats, no Lean output, no network."""
from math import factorial as fact
import sympy as sp

x, a, q, r, z, s = sp.symbols("x a q r z s")


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def family(m):
    return sum(sp.Rational(fact(m), fact(i)*fact(j)*fact(k)*fact(l)*12**k)
               * x**i*q**j*r**l
               for l in range(m//4 + 1)
               for k in range((m-4*l)//3 + 1)
               for j in range((m-4*l-3*k)//2 + 1)
               for i in [m-4*l-3*k-2*j])


def monic(poly):
    return sp.Poly(poly, r, domain=sp.QQ).monic()


def boundary(n, equation, v, w, triple, other):
    """Check every algebraic parameter a of equation(a)=0 at q=v(a), r=w(a)."""
    eq = sp.Poly(equation, a, domain=sp.QQ)
    check(eq.is_sqf, "reduced parameter polynomial")

    def reduce(expr):
        num, den = sp.cancel(expr).as_numer_denom()
        dn = sp.Poly(den, a, domain=sp.QQ)
        check(sp.gcd(dn, eq).degree() == 0, "nonunit denominator")
        return (sp.Poly(num, a, domain=sp.QQ)*sp.invert(dn, eq)).rem(eq)

    def zero(expr):
        return reduce(expr).is_zero

    def unit(expr):
        return sp.gcd(reduce(expr), eq).degree() == 0

    f = family(n)
    d = sp.discriminant(f, x)
    b = sp.discriminant(d, q)
    check(monic(b) == monic(triple**4 * other**2), "outer polynomial")
    check(monic(triple*other).is_sqf, "base factors share a zero")
    check(unit(w) and zero(triple.subs(r, w)) and unit(other.subs(r, w)), "quartic locus")
    num = sp.cancel(r-w).as_numer_denom()[0]
    check(monic(sp.resultant(equation, num, a)) == monic(triple), "projection")
    # Remove the spatial cube exactly, then ensure no further contacts in that fibre.
    f0 = f.subs({q:v, r:w})
    residual, rem = sp.div(f0, (x-a)**3, x, domain=sp.QQ.frac_field(a))
    check(all(zero(t) for t in sp.Poly(rem, x).all_coeffs()), "spatial remainder")
    check(unit(residual.subs(x, a)) and unit(sp.discriminant(residual, x)), "spatial isolation")
    d0 = d.subs(r, w)
    remq, small = sp.div(d0, (q-v)**3, q, domain=sp.QQ.frac_field(a))
    remq = sum(reduce(c).as_expr()*q**i for (i,), c in sp.Poly(remq, q).terms())
    check(all(zero(t) for t in sp.Poly(small, q).all_coeffs()), "heat remainder")
    check(unit(remq.subs(q, v)) and unit(sp.discriminant(remq, q)), "heat isolation")

    # Weighted Taylor coefficients of D(v+h^2*z,w+h^3) through h^6.
    def taylor(i, j):
        return d.diff(q, i).diff(r, j).subs({q:v, r:w}) / (fact(i)*fact(j))

    for i in range(4):
        for j in range(3):
            if 2*i+3*j < 6:
                check(zero(taylor(i, j)), ("unexpected lower weight", i, j))
    leading = taylor(3, 0)
    C = -sp.Rational(9, 2048)/w**2
    check(unit(leading) and zero(taylor(0, 2)+leading*C), "wrong signed coefficient")
    check(unit(taylor(0, 2)-leading*C), "reversed sign control")
    check(sp.cancel(sp.discriminant(z**3-C, z) + 27*C**2) == 0, "local discriminant")
    print(f"n={n}: {eq.degree()} algebraic triples; isolated in space and heat; "
          "weight 6, signed ratio, local coefficient and outer order 4 verified.")
    if other != 1:
        print(f"n={n}: {monic(other).degree()} separate order-2 outer zeros off the triple locus.")


def main():
    for m in range(4, 16):
        f = family(m)
        check((f.diff(q)-f.diff(x, 2)).expand() == 0, ("heat", m))
        check((f.diff(r)-f.diff(x, 4)).expand() == 0, ("quartic", m))
        e = 16*r*f.diff(r)+f.diff(x, 3)+8*q*f.diff(x, 2)+4*x*f.diff(x)-4*m*f
        check(e.expand() == 0, ("Euler", m))
    print("n=4..15: exact heat, quartic and weighted Euler identities.")
    boundary(4, 4*a**3-1, -a**2/2, -a/16, 16384*r**3+1, sp.Integer(1))
    boundary(5, 16*a**6-20*a**3-5, -(2*a**3+1)/(12*a),
             a**4/36-a/18-1/(288*a**2), 6710886400*r**6-81920*r**3-1,
             13743895347200*r**6+2855075840*r**3+148877)
    # Synthetic heat polynomials, not asserted to be members of the Appell family.
    for tail, expected in ((q-1, 4), ((q-1)**2-s, 5), ((q-1)**2-s**2, 6)):
        poly = (q**3-7*s**2)*tail
        out = sp.Poly(sp.discriminant(poly, q), s)
        check(min(i for (i,) in out.monoms()) == expected, ("residual order", expected))
    print("Synthetic residual controls: orders 4, 5, 6. Local cubic unchanged.")


if __name__ == "__main__":
    main()
