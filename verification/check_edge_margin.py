"""Exact first-contact tests. No data files or approximate roots are used."""
import json
from math import factorial as fac
import sympy as sp

if not __debug__:
    raise RuntimeError("Assertions are required.")

q, y = sp.symbols("q y")
Q = sp.Rational
T = Q(175,27)


def p(m):
    return sp.Poly(sum(
        fac(m)*y**(m-2*i-3*j)*q**i /
        (12**j*fac(i)*fac(j)*fac(m-2*i-3*j))
        for j in range(m//3+1) for i in range((m-3*j)//2+1)
    ), y, q, domain="QQ")


def verify(m):
    f = p(m)
    disc = sp.Poly(sp.discriminant(f.as_expr(),y),q)
    (l,h), mult = disc.intervals(eps=Q(1,10**20))[0]
    assert mult == 1 and l < h < 0
    assert disc.count_roots(-sp.oo,l)==0 and disc.count_roots(l,h)==1
    assert f.eval(q,l).count_roots(-sp.oo,sp.oo)==m
    assert f.eval(q,h).count_roots(-sp.oo,sp.oo)==m-2
    # c in [a,b]. The test point z is at/below the proposed upper bound
    # for every q throughout the bracket, since the numerator is positive.
    a,b = -8*h/3, -8*l/3
    z = (2*m+1+a**3-T)/(2*b)
    assert z > 0
    for k in range(m+1):
        # P_m^(m-k) is a positive multiple of P_k. At fixed z all
        # coefficients as a polynomial in q are nonnegative.
        coeff = p(k).eval(y,z)
        assert all(t>=0 for t in coeff.all_coeffs())
        lower = sum(t*(l if i%2 else h)**i for (i,),t in coeff.terms())
        assert lower > 0, (m,k)
    return {"degree":m, "q":[str(l),str(h)], "barrier":str(z),
            "strictly_positive_taylor_coefficients":m+1}


def main():
    denom = sum(w*fac(4+j) for j,w in enumerate([1,1,Q(1,4)]))
    numer = sum(w*fac(5+j) for j,w in enumerate([1,1,Q(1,4)]))
    assert numer/denom == T
    # At the cubic contact c^3=4/27 and c*y=1/3.
    assert 7+Q(4,27)-2*Q(1,3)==T
    assert sp.expand(sp.discriminant(p(3).as_expr(),y))==-864*q**3-Q(27,4)
    rows = [verify(m) for m in range(4,17)]
    print(json.dumps(dict(sympy=sp.__version__, sharp=str(T), equality=3, strict=rows),
                     indent=2))


if __name__=="__main__":
    main()
