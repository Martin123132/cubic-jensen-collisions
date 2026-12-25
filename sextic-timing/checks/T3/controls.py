"""T3 arithmetic controls. No Lean expressions or precomputed coefficients are read."""
from itertools import product
from math import factorial, prod
from fractions import Fraction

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
                mat[k][j] = (mat[k][j]*pivot-mat[k][i]*mat[i][j])//prev
        prev = pivot
    return sign*mat[10][10]


def lagrange(nodes,p):
    # Polynomial coefficients in descending order on 16 distinct heat nodes.
    rows = []
    for i in nodes:
        q = [1]
        for j in nodes:
            if j != i:
                q = [(a-j*b)%p for a,b in zip(q+[0],[0]+q)]
        den = prod(i-j for j in nodes if i!=j)
        rows.append([z*pow(den,-1,p)%p for z in q])
    return list(zip(*rows))


def rank(rows,p):
    a = [list(row) for row in rows]
    i = 0
    for j in range(4):
        k = next((k for k in range(i,len(a)) if a[k][j]%p),None)
        if k is None:
            continue
        a[i],a[k] = a[k],a[i]
        for k in range(i+1,len(a)):
            z = a[k][j]*pow(a[i][j],-1,p)%p
            a[k] = [(u-z*v)%p for u,v in zip(a[k],a[i])]
        i += 1
    return i


def jacobian(x,p,nodes,weights):
    # One step of length p, subtract before reducing modulo p. This extracts
    # each derivative mod p even at singular matrices, with no inverse of a result.
    base = [raw(x,t) for t in nodes]
    columns = []
    for i in range(4):
        y = list(x)
        y[i] += p
        values = []
        for t,b0 in zip(nodes,base):
            u,r = divmod(raw(y,t)-b0,p)
            check(not r,"integral difference")
            values.append(u*pow(NORMAL,-1,p)%p)
        columns.append([sum(a*b for a,b in zip(w,values))%p for w in weights])
    return list(zip(*columns))


def grid():
    nodes = list(range(-7,9))
    p = 1000003
    weights = lagrange(nodes,p)
    counts = dict(even=0,pure=0,a_only=0,c_only=0,both=0)
    points = list(product(range(-2,3),(-1,0,1),range(-2,3),(-1,0,1)))
    for x in points:
        a,b,c,d = x
        rows = jacobian(x,p,nodes,weights)
        check(all(not any(r) for r in rows[:3]),"constant rows")
        if not a and not c:
            counts["even"] += 1
            check(all(r[0]==r[2]==0 for r in rows),"even tangent")
            check(rank(rows,p)<4,"impossible even rank")
        elif not a and not b and not d:
            counts["pure"] += 1
            check(rank(rows[3:12],p)==3 and rank(rows[3:13],p)==4,"pure rank jump")
            check(all(r[1]==(12960*c**4%p if j==12 else 0)
                      for j,r in enumerate(rows)),"response support")
        else:
            counts["both" if a and c else "a_only" if a else "c_only"] += 1
            check(rank(rows[3:11],p)==4,("prefix rank",x))
    check(min(counts.values())>0,"empty case")
    print(f"{len(points)} sources, {80*len(points)} exact determinants, derivatives mod {p}: PASS")
    print("Cases: "+", ".join(f"{name}={n}" for name,n in counts.items()))


def pure():
    # Exact characteristic-zero confirmation. Each Sylvester row has degree
    # at most one in b, so 12 nodes determine the polynomial in that variable.
    # Use 16 t-nodes for the degree-15 record, not only a nonzero test time.
    nodes = list(range(-5,7))
    def weight(i):
        basis = [Fraction(1)]
        for j in nodes:
            if j != i:
                basis = [(a-j*b)/(i-j) for a,b in zip(basis+[0],[0]+basis)]
        return basis[-2]
    w = [weight(i) for i in nodes]
    for c in (-4,-1,1,3):
        for t in range(-7,9):
            val = sum(v*raw((0,i,c,0),t) for v,i in zip(w,nodes))/NORMAL
            check(val == 12960*c**4*t**3,"pure derivative")
            if t:
                check(val != -12960*c**4*t**3,"wrong sign accepted")
    print("768 rational-interpolation determinants, 64 pure derivatives, 60 sign controls: PASS")


if __name__ == "__main__":
    grid()
    pure()
