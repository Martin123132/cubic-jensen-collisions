"""Arb verification of the interpolated double root. See convexity.tex for bounds."""
import sys
from time import monotonic
from flint import arb as R, ctx
from errors import check_errors

J, K = 80, 144
O = R(0)


def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def coef(a, b, n):
    out = [R(1), a]
    for i in range(2, n):
        out.append((a*out[-1]+2*b*out[-2])/i)
    return out[:n]


def moments():
    # Im integral omega v^l exp(v^4/16-2v+3v^2/4) dr. No division by pi.
    ctx.prec = 1152
    M = 1400
    g = [2**i * (R(i+1)/4).gamma()/2 for i in range(4)]
    for j in range(4, M+2):
        g.append(4*(j-3)*g[-4])
    d = R(2).sqrt()/2
    sine = [O, d, -R(1), d, O, -d, R(1), -d]
    v = [g[j]*sine[(j+1)%8] for j in range(M+2)]
    h = coef(R(-2), R(3)/4, M)
    m = [sum((h[i]*v[i+b] for i in range(M)), O)+R(0,2**-1000) for b in range(3)]
    for j in range(5*J+K+6):
        m.append(8*m[j]-6*m[j+1]-4*j*m[max(j-1,0)])
    return m


def table():
    m = moments()
    ps = [[R(1)]]
    # j p_j = sum_{l=1}^j (-1)^l (1+l z/(4(l+4))) p_{j-l}.
    for j in range(1,J):
        row = [O]*(j+1)
        for l in range(1,j+1):
            d = (-1)**l
            g = R(d*l)/(4*(l+4))
            for r, val in enumerate(ps[j-l]):
                row[r] += d*val
                row[r+1] += g*val
        ps.append([v/j for v in row])
    out = []
    for k in range(K+4):
        out.append([sum((v*m[k+j+4*r] for r,v in enumerate(row)),O) for j,row in enumerate(ps)])
    ctx.prec = 136
    return [[v+O for v in row] for row in out]


def ejet(e, mat, partials):
    u,v,w = [],[],[]
    for row in mat:
        a=b=c=O
        for val in reversed(row):
            if partials:
                c = c*e+2*b
                b = b*e+a
            a = a*e+val
        u.append(a)
        v.append(b)
        w.append(c)
    return u,v,w


def scan(x,s,pol,more=False,rigorous=True):
    h = coef(x+2,s-R(3)/4,K)
    err = R(0,R(1)/10000) if rigorous else O
    def p(a,b):
        z = pol[a]
        return sum((h[i]*z[i+b] for i in range(K)),err)
    jet = [p(0,j) for j in range(4)]
    if more:
        jet += [p(0,4),p(1,0),p(1,1),p(1,2),p(2,0)]
    return jet


def candidate(e, mat, x, s):
    # Only the subsequently verified box matters, not the Newton prediction.
    pp = ejet(e,mat,False)
    for _ in range(4):
        f,g,h,l = scan(x,s,pp,rigorous=False)
        det = h*h-g*l
        x,s = (x-(h*g-l*f)/det).mid(),(s-(h*f-g*g)/det).mid()
    return x,s


def main(N):
    start = monotonic()
    check_errors(J,K)
    mat = table()
    x,s = R(-2),R(3)/4
    last = None
    stats = {}
    def record(name, a):
        if name in stats:
            stats[name] = stats[name].union(a)
        else:
            stats[name] = a
    for i in range(N):
        need(monotonic()-start < 220, "time limit")
        mid = R(2*i+1)/(16*N)
        rad = R(1)/(16*N)
        x,s = candidate(mid,mat,x,s)
        e = mid+R(0,rad)
        box = ejet(e,mat,True)
        # Outer box and half-size image: overlap joins adjacent solutions.
        rx,rs = R(1)/128,R(1)/256
        X,S = x+R(0,rx),s+R(0,rs)
        need(abs(X+2)<R(45)/100 and abs(S-R(3)/4)<R(1)/10, ("domain",i,X,S))
        f,g,h0,l0 = scan(x,s,box)
        F,G,H,L = scan(X,S,box)
        need(H>0, ("H",i,H))
        # A fixed approximate inverse of D(F_x,F).
        b = 1/h0.mid()
        a = -l0.mid()*b*b
        row1 = abs(1-b*H-a*G)+abs(b*L+a*H)*rs/rx
        row2 = abs(b*G)*rx/rs+abs(1-b*H)
        r1 = abs(b*g+a*f)/rx+row1
        r2 = abs(b*f)/rs+row2
        need(r1<R(1)/2 and r2<R(1)/2, ("Krawczyk",i,x,s,r1,r2,f,g,H,L))
        if last:
            need(abs(last[0]-x)<rx/2 and abs(last[1]-s)<rs/2, ("join",i))
        last = x,s
        # The inclusion just proved confines the branch to the inner box.
        Xi,Si = x+R(0,rx/2),s+R(0,rs/2)
        _,_,H,L,U,Fe,Ge,He,Fee = scan(Xi,Si,box,True)
        need(H>0, ("inner H",i))
        ds = -Fe/H
        dx = -(Ge+L*ds)/H
        dds = dx*dx-(Fee+2*He*ds+U*ds*ds)/H
        need(abs(ds)<2 and abs(dx)<12 and abs(dds)<64, ("jets",i,ds,dx,dds))
        alpha = R(8)/3
        w = 1-alpha*e*e*Si
        curvature = w*(2*alpha*e*e*(2*Si+e*ds)**2+w*(4*Si-e*ds-e*e*dds))
        need(curvature>R(2905)/1000 and curvature<R(336)/100, ("curvature",i,curvature))
        record("curvature",curvature)
        # Vertical strip at fixed x; F_s = F_xx.
        Sv = S+R(-1)/128+R(0,R(1)/128)
        need(abs(Sv-R(3)/4)<R(1)/10, ("strip domain",i,Sv))
        Hv = scan(X,Sv,box)[2]
        need(Hv>0, ("strip",i,Hv))
        for key,z in zip(("x","s","H","r1","r2","ds","dx","dds","strip"),(X,S,H,r1,r2,ds,dx,dds,Hv)):
            record(key,z)
        if i in [0,N-1]:
            print("cell",i,"center",x.str(19),s.str(19),flush=True)
        if i == N-1:
            need(abs(x+R(1738)/1000)<R(1)/1024, "anchor center x")
            need(abs(s-R(78)/100)<R(1)/2048, "anchor center s")
            print("anchor center passed")
        if (i+1)%128 == 0:
            print("completed",i+1,flush=True)
    for key,z in stats.items():
        print(key, z.lower().str(10), z.upper().str(10))
    print("PASS",N)


if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 512)
