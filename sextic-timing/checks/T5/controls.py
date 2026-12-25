"""T5 exact controls. Determinant routines inherited from T3/T4, independent of Lean rows."""
from math import factorial, prod
from fractions import Fraction as F
from random import Random

NORMAL = prod(k**k for k in range(1,7))


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def derivative(f):
    return [(len(f)-1-i)*x for i,x in enumerate(f[:-1])]


def heat(x, t):
    # Initial data, followed by exp(t D^2/2) in integer arithmetic.
    a,b,c,d = x
    g = [1,0,0,40*a,90*b,144*c,40*a*a+120*d]
    f = g[:]
    for k in range(1,4):
        g = derivative(derivative(g))
        for i,w in enumerate(g,2*k):
            z,r = divmod(w,2**k * factorial(k))
            check(not r,"Taylor basis")
            f[i] += z*t**k
    return f


def raw(x,t):
    # Exact fraction-free determinant. Zero pivots are handled by row exchange.
    f = heat(x,t)
    g = derivative(f)
    mat = [[0]*i + row + [0]*(m-i-1)
           for row,m in ((f,5),(g,6)) for i in range(m)]
    prev, sign = 1,1
    for i in range(10):
        r = next((k for k in range(i,11) if mat[k][i]),None)
        if r is None:
            return 0
        if i != r:
            mat[i],mat[r] = mat[r],mat[i]
            sign = -sign
        pivot = mat[i][i]
        for k in range(i+1,11):
            for j in range(i+1,11):
                mat[k][j], rem = divmod(mat[k][j]*pivot-mat[k][i]*mat[i][j],prev)
                check(not rem, 'Bareiss division')
        prev = pivot
    return sign*mat[10][10]


def value(f,x):
    y = 0
    for a in f:
        y = y*x+a
    return y


def records():
    # Exercise the shift and actual Sylvester determinant, including the bad c=0.
    total = 0
    for c in range(-32,33):
        x = (0,0,c,0)
        w = c*c
        for t in (-100,0,13):
            for z in range(-9,11):
                q = t+z
                g = q**15+72*w*q**10+432*w*w*q**5-6912*w**3
                check(raw(x,q) == NORMAL*g, 'normalized record or heat direction')
                dg = 15*q**14+720*w*q**9+2160*w*w*q**4
                unit = (-540*w-15*q**5)*g + (60*w+q**5)*q*dg
                check(unit == 3732480*c**8, 'Bezout identity')
                check((unit != 0) == (c != 0), 'vanishing label')
                total += 1
        if c > 0:
            f = heat(x,-100)
            check(f == [1,0,-1500,0,450000,144*c,-15000000], 'raw coefficients')
            for j,z in enumerate((-40,-20,-10,0,10,20,40)):
                check((-1)**j*value(f,z)>0,'alternating signs')
    # Independent isolation of the three roots of the reduced seed cubic.
    g = [1,72,432,-6912]
    for l,r in ((-64,-63),(-20,0),(0,10)):
        check(value(g,l)*value(g,r)<0,'cubic brackets')
    check(228**5 < 63*100**5 and 230**5 > 64*100**5, 'seed radius')
    print(f"{total} Sylvester determinants and Bezout evaluations; 224 signs; 3 cubic brackets: PASS")


def radius_trials():
    for i in range(1025):
        r = F(1024+i,1024)
        c = r**5
        f = [1,0,-1500,0,450000,144*c,-15000000]
        def err(s):
            g = [1,0,-1500,0,450000,144*s,-15000000]
            return max(abs(a-b) for a,b in zip(f,g))
        d = min(err(1),err(-1))
        check(d == 144*(c-1) and 1<=c<=32,'one reflection')
        u = r*r-1
        check(360*u <= d <= 1488*u,'two-sided constants')
        check((d == 1488*u) == (i==0 or i==1024),'upper endpoint')
        check((d == 360*u) == (i==0),'lower endpoint')
        if i==1:
            check(d<361*u,'coarse lower constant negative control')
    print("1025 rational arc parameters, exact endpoint and reflection checks: PASS")


def norm2(z):
    return sum(d*d for d in z)


def feasible(cost, cap):
    # Augmenting paths; vertices remain distinct even with equal coordinates.
    n = len(cost)
    owner = [-1]*n
    def augment(i,seen):
        for j,d in enumerate(cost[i]):
            if d>cap or j in seen:
                continue
            seen.add(j)
            if owner[j]<0 or augment(owner[j],seen):
                owner[j]=i
                return True
        return False
    return all(augment(i,set()) for i in range(n))


def matching():
    gen = Random(20051225)
    total = 0
    for trial in range(120):
        base = [(gen.randrange(-9,10),gen.randrange(-9,10)) for _ in range(15)]
        if trial%2:
            base[4:12]=base[:2]*4
        if trial%15==0:
            base=[(0,0)]*15
        a,b = gen.randrange(-40,41),gen.randrange(-40,41)
        def labels(r):
            L=[(r*r*x-a,r*r*y-b) for x,y in base]
            gen.shuffle(L)
            return L
        for r,s in ((0,0),(0,3),(4,0),(1,1),(1,2),(3,2),(11,7),(5,6)):
            u,v=labels(r),labels(s)
            cost=[[(x-y)**2+(a1-b1)**2 for y,b1 in v] for x,a1 in u]
            exact=(r*r-s*s)**2*max(map(norm2,base))
            check(feasible(cost,exact),'claimed matching missing')
            check(not feasible(cost,exact-1),'cheaper matching')
            total += 1
    print(f"{total} shuffled 15-point Gaussian-integer cases: optimal cost passed, lower cap rejected")


if __name__=='__main__':
    records()
    radius_trials()
    matching()
