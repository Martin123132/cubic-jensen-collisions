"""T4 exact controls. Determinant routines inherited from T3, independent of Lean rows."""
from math import factorial, prod
from fractions import Fraction as F
from itertools import product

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


def dilation(x, r):
    return tuple(r**j*v for j,v in enumerate(x,3))


def chart(coeff):
    t,a = F(coeff[2],15),F(coeff[3],40)
    b = (coeff[4]-45*t*t)/90
    c = (coeff[5]-120*a*t)/144
    d = (coeff[6]-15*t**3-90*b*t-40*a*a)/120
    return t,(a,b,c,d)


def grid():
    nodes = range(-7,9)
    # Lagrange extraction of the two highest coefficients of the heat record.
    weights = [F(1,prod(i-j for j in nodes if i!=j)) for i in nodes]
    ndet = charts = rows = 0
    for x in product((-1,0,1), repeat=4):
        for b in (-3,0,5):
            check(chart(heat(x,b)) == (b,x),'chart inversion')
            charts += 1
            top, second = 0,0
            for t,w in zip(nodes,weights):
                u = b+t
                v = raw(x,u)
                ndet += 1
                top += w*v
                second += (t-sum(nodes))*w*v
                if x == (0,0,0,0):
                    check(v == NORMAL*u**15,'complete collapse')
                for r in (-1,2,7):
                    y = dilation(x,r)
                    check(heat(y,r*r*u) == [z*r**i for i,z in enumerate(heat(x,u))],
                          'spatial dilation')
                    check(raw(y,r*r*u) == r**30*v,'record dilation')
                    ndet += 1
            check(top == NORMAL and second == 15*b*NORMAL,'heat mean or normalization')
            rows += 1
    print(f"{ndet} exact Sylvester determinants; {charts} chart inversions; {rows} mean checks: PASS")


def sorted_cost(u,v):
    # Exact optimal bottleneck for arbitrary real lists by uncrossing.
    return max(abs(a-b) for a,b in zip(sorted(u),sorted(v)))


def matches():
    # Synthetic multisets. Include ties, different scales and both zero and nonzero shifts.
    cases = 0
    for k in range(1,41):
        u = [F((i*i+k*i)%9-3,k) for i in range(15)]
        for v in ([0]*15, u[:], [F((i**3+2*k)%11,5) for i in range(15)]):
            for r in (F(1,1000),F(1,7),F(1),F(13)):
                for a,b in ((-8,1),(0,0),(4,4)):
                    left = [r*r*(z-sum(u)/15)-a for z in u]
                    right = [r*r*(z-F(sum(v),15))-b for z in reversed(v)]
                    d = sorted_cost(left,right)
                    t = sorted_cost([z+a for z in left],[z+b for z in right])
                    check(abs(a-b) <= d and t <= d+abs(a-b) <= 2*d,'centering')
                    unscaled = sorted_cost([z-sum(u)/15 for z in u],
                                           [z-F(sum(v),15) for z in v])
                    check(t == r*r*unscaled,'matching cost')
                    cases += 1
    # Each odd coordinate can be individually perfect yet no single sign can be.
    x,y = (1,0,1,0),(1,0,-1,0)
    check(all(min(abs(a-b),abs(a-(-1)**j*b)) == 0
              for j,(a,b) in enumerate(zip(x,y),3)), 'local sign test')
    check(min(max(abs(a-b) for a,b in zip(x,dilation(y,r))) for r in (-1,1)) == 2,
          'single sign')
    check(any(raw(x,t)!=raw(y,t) for t in range(16)),'mixed signs escaped')
    print(f"{cases} exact real-list matchings; mixed-reflection negative control: PASS")


if __name__ == "__main__":
    grid()
    matches()
