"""Exact local model tests, no network, no inputs from the original builder."""
import json
from math import factorial as fac
import sympy as S

if not __debug__:
    raise RuntimeError("Do not disable assertions.")
y, q, x, t = S.symbols("y q x t")
Q = S.Rational


def hermite(m):
    return S.Poly(sum(fac(m)*y**(m-2*r-3*s)*q**r /
                      (12**s*fac(r)*fac(s)*fac(m-2*r-3*s))
                      for s in range(m//3+1)
                      for r in range((m-3*s)//2+1)), y, q, domain="QQ")


def via_recurrence(k, d, n):
    # d = D^(-1/3), not 1/D.
    A = S.Poly(y + Q(2*n+1,4)*d*(1+2*q*d), y,q,domain="QQ")
    B = S.Poly((1+d*d*y)*(2*q-d*y),y,q,domain="QQ")
    C = S.Poly((1+2*q*d)**2/4,y,q,domain="QQ")
    R = S.Poly(1,y,q,domain="QQ")
    for _ in range(k):
        R = A*R+B*R.diff(y)+C*R.diff(q)
    return R


def raw_transform(coeffs, time, degree, n):
    # Actual time evolution in the original monomial basis. Then apply the
    # normalized falling factorial, even when it kills high-degree terms.
    vals = [0]*len(coeffs)
    for j, a in enumerate(coeffs):
        term = a
        for k in range(j,-1,-1):
            vals[k] += term
            term = term*time*k*(4*k+4*n-2)/(j+1-k)
    ratio = S.Integer(1)
    for j in range(len(vals)):
        vals[j] *= ratio
        ratio *= 1-Q(j,degree)
    return vals


def direct(k, N, n, rho):
    d = Q(1,N)
    time = rho*d**3*(1+2*q*d)/8
    z = rho*(1+y*d*d)
    coeffs = S.Poly((x-rho)**k,x).all_coeffs()[::-1]
    vals = raw_transform(coeffs,time,N**3,n)
    return S.Poly(sum(c*z**j for j,c in enumerate(vals))/(rho*d*d)**k,
                  y,q,domain="QQ")


def limit_and_threshold(m):
    P = hermite(m)
    T = P.diff(y)
    assert P.diff(q)==T.diff(y)
    assert T==m*hermite(m-1)
    assert T.diff(y).diff(y) + 8*q*T.diff(y) + 4*y*T == 4*m*P
    # The differential equation after the real gauge f=exp(-c*y)P.
    c = -8*q/3
    assert S.expand((3*c/4+2*q))==0
    assert S.expand(3*c**2/4+4*q*c+3*c**2/4)==0
    assert S.expand(c**3/4+2*q*c**2+c**3/2)==0
    if m==2:
        assert P.as_expr()==y*y+2*q
        return None
    disc = S.Poly(S.discriminant(P.as_expr(),y),q)
    # The most negative real discriminant zero is the end of the simple
    # hyperbolic ray. Rational isolation + exact root counts on both sides.
    intervals = disc.intervals(eps=Q(1,10**12))
    (lo,hi),mult = intervals[0]
    assert hi<0 and mult==1 and hi-lo<=Q(1,10**12)
    L, R = lo-Q(1,10**10),hi+Q(1,10**10)
    if len(intervals)>1:
        assert R<intervals[1][0][0]
    assert disc.eval(L)*disc.eval(R)<0
    counts = [int(P.eval(q,u).count_roots(-S.oo,S.oo)) for u in (L,R)]
    assert counts==[m,m-2]
    if m==3:
        assert disc.as_expr()==-864*q**3-Q(27,4)
        assert 128*lo**3+1<=0<=128*hi**3+1
    return {"m":m,"q_interval":[str(lo),str(hi)],"q_approx":float((lo+hi)/2),
            "disc_multiplicity":mult,"sides":list(map(str,(L,R))),"real_counts":counts}


def finite_sides(m, N, n, rho, B, q_left, q_right):
    base = S.Poly((x-rho)**m*(1+B*(x-rho)),x)
    results = []
    for v in (q_left,q_right):
        time = rho*(1+2*v/N)/(8*N**3)
        vals = raw_transform(base.all_coeffs()[::-1],time,N**3,n)
        P = S.Poly.from_list(vals[::-1],x,domain="QQ")
        assert P.degree()==base.degree() and P.is_sqf
        results.append(int(P.count_roots(-S.oo,S.oo)))
    assert results==[base.degree(),base.degree()-2],(m,N,n,rho,B,results)
    return dict(m=m, cube_root_D=N, n=n,rho=str(rho),unit_slope=str(B),
                q_test=list(map(str,(q_left,q_right))),real_counts=results)


def main():
    seq = [limit_and_threshold(m) for m in range(2,17)][1:]
    assert all(Q(a["q_interval"][0])>Q(b["q_interval"][1]) for a,b in zip(seq,seq[1:]))
    direct_count = 0
    for N,n,rho in [(1,0,-1),(2,2,Q(-3,2)),(5,0,-7),(19,3,Q(-4,7))]:
        for k in range(0,10):
            assert direct(k,N,n,rho)==via_recurrence(k,Q(1,N),n)
            direct_count+=1

    # Verify the first-order correction independently of the original scripts.
    for n in (0,1,7):
        cur = hermite(0)
        corr = S.Poly(0,y,q,domain="QQ")
        for k in range(1,17):
            corr = (y*corr+2*q*corr.diff(y)+corr.diff(q).mul_ground(Q(1,4))
                    +cur.mul_ground(Q(2*n+1,4))-y*cur.diff(y)+q*cur.diff(q))
            cur = y*cur+2*q*cur.diff(y)+cur.diff(q).mul_ground(Q(1,4))
            assert cur==hermite(k)
            assert 4*corr==(2*n+1)*cur.diff(y)-2*y*cur.diff(y).diff(y)

    finite = []
    for row in seq[:6]:
        v = Q(row["q_interval"][0])
        finite.append(finite_sides(row["m"],256,1,Q(-3,2),0,v-Q(1,40),v+Q(1,40)))
    # Triple-root tests at higher resolution than the leading cubic theorem.
    # Integer bracketing of y_3^3=1/4, q_3=-y_3^2/2.
    yl = Q(S.integer_nthroot(10**60//4,3)[0],10**20)
    yr = yl+Q(1,10**20)
    assert 4*yl**3<1<4*yr**3
    for N in (512,2048):
        for n in (0,3):
            for B in (0,Q(1,3),Q(-4,3)):
                v = Q(2*B-3*n-2,8)
                left = -yr**2/2+yl/(2*N)+(v-Q(1,20))/N**2
                right = -yl**2/2+yr/(2*N)+(v+Q(1,20))/N**2
                finite.append(finite_sides(3,N,n,-1,B,left,right))
    # Two wrong-sign controls and a missing-third-derivative control.
    assert hermite(3).as_expr()!=y**3+6*q*y-Q(1,2)
    assert hermite(3).as_expr()!=y**3-6*q*y+Q(1,2)
    assert hermite(3).as_expr()!=y**3+6*q*y
    print(json.dumps(dict(sympy=S.__version__, direct_bivariate_checks=direct_count,
        first_order_checks=48, limit_thresholds=seq, finite_models=finite, negative_controls=3),
        sort_keys=True,indent=2))


if __name__=="__main__":
    main()
