"""Redundant consistency tests; not used to prove any universal estimate."""
from math import comb
from time import monotonic
from flint import arb as R, ctx
from continuum import need, table, ejet, coef


def direct(n,x,s):
    """Original recurrence for C^j P_j/j!, no use of the contour or its table."""
    ctx.prec = 2*n+512
    C = R(4*n)**(R(1)/3)
    e = 1/R(4*n).sqrt().sqrt()
    q = -3*C/8+s/C.sqrt()
    y = 3*C*C/4-2*s*C.sqrt()+x/(C*e)
    # C^(-1/4)=1/(C*e). The exponential factor removes the central value at u=C.
    a,b,c = C*y, 2*C*C*q, R(n)
    p = [R(0)]*4+[R(1)]
    for j in range(1,n+1):
        p.append((a*p[-1]+b*p[-2]+c*p[-3])/j)
        p.pop(0)
    scale = R.pi()*(-a-b/2-c/3).exp()/e
    out = []
    for l in range(5):
        z = sum((-1)**(l-i)*comb(l,i)*p[4-i] for i in range(l+1))
        out.append(scale*z/e**l)
    return e,out


def check():
    start = monotonic()
    mat = table()
    counts = [0,0,0]
    for n0 in (1024,2048,4096):
        for x,s in ((R(-7)/4,R(25)/32), (R(-2),R(3)/4),(R(-19)/8,R(21)/32)):
            need(monotonic()-start < 180,"time limit")
            rows = [direct(n,x,s) for n in range(n0,n0+3)]
            ctx.prec = 136
            h = coef(x+2,s-R(3)/4,144)
            # Consecutive divided differences, normalized to derivatives.
            for order in range(3):
                for i,(_,values) in enumerate(rows[:3-order]):
                    e = rows[i][0].union(rows[i+order][0]) if order else rows[i][0]
                    z = ejet(e,mat,True)[order]
                    for l,value in enumerate(values):
                        test = sum(h[k]*z[k+l] for k in range(144)) + R(0,R(1)/10000)
                        need(value.rad()<R(1)/10**20, ("direct width",n0,i,l))
                        need(test.contains(value), ("containment",n0,i,order,l,value,test))
                        counts[order] += 1
                # Keep the original nodes: row i now spans i,...,i+order+1.
                for i in range(len(rows)-order-1):
                    width = rows[i+order+1][0]-rows[i][0]
                    rows[i] = (rows[i][0],[(order+1)*(v-u)/width
                                           for u,v in zip(rows[i][1],rows[i+1][1])])
        print("checked",n0,"through",n0+2,flush=True)
    need(counts==[135,90,45],counts)
    print("direct / first / second checks:",*counts)
    print("PASS (consistency only)")


if __name__ == "__main__":
    check()
