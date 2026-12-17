"""Exact checks for the order of real collisions. No original builder imported."""
import json
import sys
from pathlib import Path
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
y, q = sp.symbols("y q")
R = sp.Rational
c = -8*q/3


def census(m, f):
    # B is the boundary expression, with the exponential and 1/8 removed.
    u = f.diff(y)
    B = 2*f*u.diff(y)-u**2-2*c*f*u+(4*y-2*c*c)*f**2
    assert f.diff(q) == u.diff(y)
    assert B.diff(y)-2*c*B == (8*m+4+4*c**3-8*c*y)*f**2
    d = sp.Poly(sp.discriminant(f.as_expr(), y), q)
    cuts = d.intervals(eps=R(1,10**10))
    assert len(cuts) == m//2
    assert sum(1 for (a,b), _ in cuts if b < 0) == m//3
    assert (d.eval(0) == 0) == (m % 3 == 2)
    data = []
    expected = m
    for (a,b), mult in cuts:
        assert mult == 1 and (a > 0 or b < 0 or a == b == 0)
        l, r = a-R(1,10**6), b+R(1,10**6)
        assert d.eval(l)*d.eval(r) < 0 and d.count_roots(l,r) == 1
        before, after = f.eval(q,l), f.eval(q,r)
        roots = before.intervals(eps=R(1,10**6))
        assert len(roots) == expected and all(k == 1 for _,k in roots)
        # A rational separator is never a root anywhere in the time bracket.
        high = roots[-2][0][0]
        low = roots[-3][0][1] if expected > 2 else high-2
        assert low < high
        s = (low+high)/2
        barrier = f.eval(y,s)
        assert barrier.eval(l)*barrier.eval(r) > 0 and barrier.count_roots(l,r) == 0
        assert before.count_roots(s,sp.oo) == 2 and after.count_roots(s,sp.oo) == 0
        expected -= 2
        assert after.count_roots(-sp.oo,s) == expected
        data.append(dict(bracket=[str(l),str(r)], separator=str(s), real_after=expected))
    return dict(m=m, events=data)


def main():
    P = [sp.Poly(1,y,q,domain="QQ"), sp.Poly(y,y,q,domain="QQ")]
    rows = []
    for m in range(2,17):
        j = m-1
        f = y*P[-1] + 2*j*q*P[-2]
        if j >= 2:
            f += R(j*(j-1),4)*P[-3]
        P.append(f)
        rows.append(census(m,f))
    assert P[3].as_expr() == y**3+6*q*y+R(1,2)
    out = dict(sympy=sp.__version__, events=sum(len(r["events"]) for r in rows), cases=rows)
    body = (json.dumps(out, indent=2)+"\n").encode("ascii")
    if sys.argv[1:] == ["--record"]:
        with Path(__file__).with_name("order_checks.json").open("xb") as dst:
            dst.write(body)
    elif sys.argv[1:]:
        raise SystemExit("Use --record once, or no arguments to replay.")
    else:
        assert Path(__file__).with_name("order_checks.json").read_bytes() == body
    print("Passed", len(rows), "degrees;", out["events"], "separated real collisions.")


if __name__ == "__main__":
    main()
