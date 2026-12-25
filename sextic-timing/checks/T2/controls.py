"""Exact cross-checks for T2. Python standard library only; no inputs to Lean."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random


def check(h, label):
    if not h:
        raise ArithmeticError(label)


def resultant(f, g):
    # High coefficients first. Fraction-free elimination on the Sylvester matrix.
    n, m = len(f)-1, len(g)-1
    a = [[0]*i + row + [0]*(count-i-1)
         for row, count in ((f, m), (g, n)) for i in range(count)]
    prev = sign = 1
    for i in range(m+n-1):
        k = next((k for k in range(i, m+n) if a[k][i]), None)
        if k is None:
            return 0
        if i != k:
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1, m+n):
            for k in range(i+1, m+n):
                w = a[j][k]*pivot - a[i][k]*a[j][i]
                a[j][k] = Q(w, prev)
        prev = pivot
    return sign*a[-1][-1]


def sextic(t, a, b, c, d):
    # Start at heat zero and apply the finite exponential by differentiation.
    f = [1, 0, 0, 40*a, 90*b, 144*c, 40*a*a+120*d]
    row = f[:]
    for k in range(1, 4):
        row = [0, 0]+[Q((6-i)*(5-i)*t*x, 2*k) for i,x in enumerate(row[:-2])]
        f = [x+y for x,y in zip(f,row)]
    return f


def derivative(f):
    return [(len(f)-i-1)*v for i,v in enumerate(f[:-1])]


def val(f, x):
    s = 0
    for v in f:
        s = s*x+v
    return s


def block(t,b,d):
    return 5*(t*t-3*b)**3-2*(t**3-9*b*t+3*d)**2


def exact():
    # Rational evaluation of the unnormalised heat resultant; no stored row formulas.
    bases = [(Q(1,3),Q(2,3),3),(Q(-1,2),Q(1,4),2),(Q(1,8),Q(-7,32),1)]
    K = prod(i**i for i in range(1,7))
    for b,d,m in bases:
        # Interpolate B(1+s) at seven integer nodes by Newton differences.
        row = [block(1+i,b,d) for i in range(7)]
        coeff = [0]*7
        basis = [Q(1)]
        for i in range(7):
            for j,x in enumerate(basis):
                coeff[j] += x*row[0]
            row = [Q(y-x,i+1) for x,y in zip(row,row[1:])]
            basis = [u-i*v for u,v in zip([0]+basis,basis+[0])]
        check(next(i for i,x in enumerate(coeff) if x) == m, "lost multiplicity")
    for b,d,_ in bases+[(0,0,0),(0,1,0),(1,0,0),(-2,5,0)]:
        for t in range(-7,9):
            f = sextic(t,0,b,0,d)
            check(9*resultant(f,derivative(f)) == K*(t**3+6*b*t+8*d)*block(t,b,d)**2,
                  "record normalization")
    print("112 rational Sylvester evaluations; losses of orders 3, 2, 1: PASS")


def contacts():
    # Lift by complete digit search for the first variation, at both signs.
    # Only a modular stress test: the theorems themselves are over C.
    counts = [0,0,0]
    for p in (11,13,17,19,23,29,31):
        for x in range(1,(p+1)//2):
            for t in range(p):
                y = x*x
                b = -(y*y+10*t*y+15*t*t)*pow(30,-1,p) % p
                d = -(y**3+15*t*y*y+(45*t*t+90*b)*y+15*t**3+90*b*t)*pow(120,-1,p) % p
                if not (y+5*t) % p or not (t**3+6*b*t+8*d) % p:
                    continue
                check(block(t,b,d) % p == 0, "contact time")
                D = 12*y*(y+5*t)
                times = []
                for a,B,c,E in ((0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(2,-3,5,7)):
                    f = sextic(t,p*a,b+p*B,p*c,d+p*E)
                    ft = [z/2 if isinstance(z,Q) else Q(z,2) for z in derivative(derivative(f))]
                    fx, fxx, ftx = derivative(f), derivative(derivative(f)), derivative(ft)
                    ts = []
                    for u in (x,-x):
                        # Two independent scalar equations modulo p^2. The spatial
                        # derivative at the base vanishes in the first equation.
                        c0, ct = val(f,u), val(ft,u)
                        tx = [h for h in range(p) if not (c0+p*h*ct) % (p*p)]
                        check(len(tx)==1, "time lift")
                        dt = tx[0]
                        g0, gt, gx = val(fx,u),val(ftx,u),val(fxx,u)
                        dx = [j for j in range(p) if not (g0+p*(j*gx+dt*gt)) % (p*p)]
                        check(len(dx)==1, "spatial lift")
                        lifted = sextic(t+p*dt,p*a,b+p*B,p*c,d+p*E)
                        check(not val(lifted,u+p*dx[0]) % (p*p)
                              and not val(derivative(lifted),u+p*dx[0]) % (p*p), "full equations")
                        ts.append(dt)
                        counts[0] += 1
                    if times:
                        h,k = ts[0]-times[0][0],ts[1]-times[0][1]
                        check((D*(h+k)+2*(90*(y+t)*B+120*E)) % p == 0, "mean sign")
                        check((D*(h-k)+2*x*(40*(y+3*t)*a+144*c)) % p == 0, "gap sign")
                        counts[1] += 1
                        counts[2] += (h-k) % p != 0
                    times.append(ts)
    check(min(counts)>0,"nonvacuous")
    print("Contact lifts %d; ordered slope pairs %d; unequal motions %d: PASS" % tuple(counts))


def sq(z):
    return int(z.real)**2+int(z.imag)**2


def match(xs,ys):
    # Perfect matching on a bipartite graph; occurrences, not values, are the vertices.
    ds = [[sq(x-y) for y in ys] for x in xs]
    def succeeds(e):
        owner = {}
        def add(i,seen):
            for j,d in enumerate(ds[i]):
                if d<=e and j not in seen:
                    seen.add(j)
                    if j not in owner or add(owner[j],seen):
                        owner[j] = i
                        return True
            return False
        return all(add(i,set()) for i in range(len(xs)))
    return next(e for e in sorted({d for row in ds for d in row}) if succeeds(e))


def match_checks():
    # Gaussian integers under 1000 are represented exactly; compare squared distances.
    rng = Random(617)
    samples = mixed = tied = repeated = 0
    def jitter():
        return complex(rng.randrange(-3,4),rng.randrange(-3,4))
    for n in range(160):
        q = [[80*i+jitter() for _ in range(2)] for i in range(3)]
        if n%4 == 0:
            q[0][0]=q[0][1]
        other = [[z+jitter() for z in row] for row in q]
        if n%5 == 0:
            other[1][1]=other[1][0]
        s = sum(q,[]) + [400]*9
        t = sum(other,[]) + [400+jitter() for _ in range(9)]
        rng.shuffle(s)
        rng.shuffle(t)
        e = match(s,t)
        for flips in product((1,-1),repeat=3):
            ok = []
            for (a,b),(c,d),h in zip(q,other,flips):
                check(sq(a+b-c-d)<=4*e,"sum")
                signs = {sign for sign in (1,-1) if sq(a-b-sign*h*(c-d))<=4*e}
                check(signs,"local sign")
                tied += len(signs)==2
                repeated += a==b or c==d
                ok.append(signs)
            check(any(u&v for u,v in combinations(ok,2)), "no consistent pair")
            mixed += not set.intersection(*ok)
            samples += 1
    check(mixed and tied and repeated,"missing edge case")
    print(f"15-entry comparisons {samples}; no all-three sign {mixed}; tied slots {tied}; repeated slots {repeated}: PASS")


if __name__ == "__main__":
    exact()
    contacts()
    match_checks()
