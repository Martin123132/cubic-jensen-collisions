"""R7 exact controls by Martin Ollett and OpenAI Codex. Standard library only."""
from math import factorial


def check(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def exponential(a, t):
    result = [0]*len(a)
    for i, x in enumerate(a):
        for j in range(i//2+1):
            mul = factorial(i)//(2**j*factorial(j)*factorial(i-2*j))
            result[i-2*j] += x*mul*t**j
    return result


def recurrence(a, t):
    J, prev = [1], []
    out = [0]*len(a)
    for j, coefficient in enumerate(a):
        for k, value in enumerate(J):
            out[k] += coefficient*value
        J, prev = [x+t*j*y for x,y in zip([0]+J,prev+[0,0])], J
    return out


def determinant(rows):
    # Fraction-free elimination, including row exchanges and singular rows.
    M = [r[:] for r in rows]
    sign, div = 1, 1
    for k in range(len(M)-1):
        pivot = next((j for j in range(k,len(M)) if M[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            M[k], M[pivot] = M[pivot], M[k]
            sign = -sign
        b = M[k][k]
        for i in range(k+1,len(M)):
            for j in range(k+1,len(M)):
                x = M[i][j]*b-M[i][k]*M[k][j]
                M[i][j], rem = divmod(x,div)
                check(not rem, "nonintegral division")
        div = b
    return sign*M[-1][-1]


def resultant_discriminant(a):
    n = len(a)-1
    f = a[::-1]
    g = [f[j]*(n-j) for j in range(n)]
    rows = [[0]*i + f + [0]*(n-2-i) for i in range(n-1)]
    rows.extend([0]*i + g + [0]*(n-1-i) for i in range(n))
    return (-1)**(n*(n-1)//2)*determinant(rows)


def hankel(a):
    # Newton sums instead of the resultant. Polynomials are monic.
    n = len(a)-1
    s = [n]
    for k in range(1,2*n-1):
        tail = sum(a[n-j]*s[k-j] for j in range(1,min(k,n+1)))
        s.append(-tail - (k*a[n-k] if k <= n else 0))
    return determinant([s[i:i+n] for i in range(n)])


def value(a, z):
    v = 0
    for c in reversed(a):
        v = v*z + c
    return v


def coprime(a, b, p):
    def trim(f):
        while f and not f[-1]:
            f.pop()
        return f
    f, g = [[x % p for x in v] for v in (a, b)]
    check(f[-1] and g[-1], "bad reduction")
    while g:
        while len(f) >= len(g):
            c = f[-1]*pow(g[-1], -1, p)
            for j in range(1,len(g)+1):
                f[-j] = (f[-j]-c*g[-j]) % p
            trim(f)
        f, g = g, f
    return len(f) == 1


# Approximate centres (scaled by D) are only proposals. Integer
# arithmetic certifies all disk, separation and matching claims.
D = 10**11


CENTRES_0 = [
    (-31418213390, 0),
    (-23708109509, 0),
    (-16359310308, -11885734668),
    (-16359310308, 11885734668),
    (-9708761870, -29880496575),
    (-9708761870, 29880496575),
    (-7326208743, -22547752037),
    (-7326208743, 22547752037),
    (6248700505, -19231522673),
    (6248700505, 19231522673),
    (19180263497, -13935277129),
    (19180263497, 13935277129),
    (20221219606, 0),
    (25417868565, -18467162484),
    (25417868565, 18467162484),
]

CENTRES_1 = [
    (-40072981070, 0),
    (-29045039541, 0),
    (-19041268990, -19489051146),
    (-19041268990, 19489051146),
    (-18026767999, -38562776242),
    (-18026767999, 38562776242),
    (-8994475174, 0),
    (824984740, -20957951602),
    (824984740, 20957951602),
    (18768913173, -19769647737),
    (18768913173, 19769647737),
    (20062221784, -35510260254),
    (20062221784, 35510260254),
    (36468165185, -8951091998),
    (36468165185, 8951091998),
]


def disk(f, z):
    # Horner coefficients of D^n f((z+u)/D) as a polynomial in u.
    x,y = z
    row = [(f[-1],0)]
    d = 1
    for k in reversed(f[:-1]):
        d *= D
        out = [(k*d,0)] + row
        for i,(a,b) in enumerate(row):
            s,t = out[i]
            out[i] = (s+a*x-b*y,t+a*y+b*x)
        row = out
    main = max(abs(w) for w in row[1])
    other = sum(abs(a)+abs(b) for j,(a,b) in enumerate(row) if j != 1)
    return main > other


def sq(a,b):
    return (a[0]-b[0])**2 + (a[1]-b[1])**2


def locate(f, z):
    check(len(z) == 15 and all(disk(f,w) for w in z), "linear term on disk boundary")
    check(all(sq(w,v)>4 for j,w in enumerate(z) for v in z[:j]), "disjoint disks")
    check(not disk(f,(0,0)), "empty disk control")
    return z


def match(costs, threshold):
    # The reached sets from an unaugmentable row give a Hall obstruction.
    n = len(costs)
    owner = {}
    def place(i):
        seen_i.add(i)
        for j in range(n):
            if j in seen_j or costs[i][j] > threshold:
                continue
            seen_j.add(j)
            if j not in owner or place(owner[j]):
                owner[j] = i
                return True
        return False
    for i in range(n):
        seen_i, seen_j = set(), set()
        if not place(i):
            return None, seen_i
    return [owner[j] for j in range(n)], None


def price(a,b):
    from math import isqrt
    u,v = locate(a,CENTRES_0),locate(b,CENTRES_1)
    costs = [[sq(x,y) for y in v] for x in u]
    # Certification of the optimum does not assume correctness of this search.
    W = sorted({d for row in costs for d in row})
    lo,hi = -1,len(W)-1
    while hi-lo>1:
        m = (lo+hi)//2
        if match(costs,W[m])[0] is None:
            lo = m
        else:
            hi = m
    q = W[hi]
    perm, _ = match(costs,q)
    _, bad = match(costs,q-1)
    check(sorted(perm)==list(range(15)), "permutation")
    check(max(costs[i][j] for j,i in enumerate(perm)) == q, "bottleneck attained")
    near = {j for i in bad for j in range(15) if costs[i][j] < q}
    check(len(near)<len(bad), "strict lower matching obstruction")
    low, high = isqrt(q)-2, isqrt(q)+3
    check(low>0, "true records separated")
    print("30 disjoint-within-list certified disks; 225 squared costs PASS")
    print(f"Centre bottleneck squared {q}/{D**2}; Hall rows {len(bad)} vs {len(near)} columns")
    print(f"Seed timing cost strictly between {low}/{D} and {high}/{D} PASS")


def records():
    a = [3125,0,0,0,0,-4050000,0,0,0,0,-13996800000,0,0,0,0,-4031078400000]
    b = [-43531,-486000,-675000,-8164800,-9720000,-4050000,-186624000,
         -1166400000,0,16796160000,-13996800000,0,0,0,0,-4031078400000]
    price(a,b)
    count = 0
    for c, rec in enumerate((a,b)):
        f = [c,1,0,0,0,0,1]
        for t in range(-16,17):
            check(resultant_discriminant(exponential(f,t)) ==
                  hankel(recurrence(f,t)) == value(rec,t), "discriminant")
            count += 1

    def derivative(f):
        return [j*f[j] for j in range(1,len(f))]
    for p in (101,1009,65537):
        for f,g in ((a,derivative(a)),(b,derivative(b)),(a,b)):
            check(coprime(f,g,p), ("gcd",p))
        check(not coprime(a,a,p), "equal-record control")
    print(f"{count} sextic identities by two determinants; 9 modular gcd tests; 3 controls PASS")


def clocks():
    count = 0
    for n in range(2,15):
        for b in (0,1):
            for c in (0,1):
                seed = [c,b]+[0]*(n-2)+[1]
                if not b:
                    check(bool(hankel(seed)) == bool(c), "zero test")
                for h in (-3,1,2):
                    f = exponential([0]*n+[1], -1)
                    f[1] += b*h**(n-1)
                    f[0] += c*h**n
                    for t in (-5,-1,0,2,7):
                        left = exponential(f,1+h*h*t)
                        right = [x*h**(n-j) for j,x in enumerate(recurrence(seed,t))]
                        check(left == right, "translation")
                        a = resultant_discriminant(left)
                        d = hankel(exponential(seed,t))
                        check(a == h**(n*(n-1))*d, "heat record")
                        count += 1
    print(f"{count} exact time/space transports, n = 2..14 PASS")


def enclose(k, c):
    # h = 2^(-k), x = m / D. Work with D^6 times the polynomial.
    H = 2**k
    D = H**6 * 2**18
    def sign(m):
        return (m**6 - 15*m**4*D**2 + 45*m*m*D**4 - 15*D**6 +
                (D//H)**5*m + c*(D//H)**6)
    pts = [x*D for x in (-4,-2,-1,0,1,2,4)]
    roots = []
    for i, (l,u) in enumerate(zip(pts,pts[1:])):
        s = (-1)**i
        check(s*sign(l)>0 and s*sign(u)<0, "six sign changes")
        while u-l>1:
            m = (l+u)//2
            v = s*sign(m)
            if v == 0:
                l = u = m
            elif v > 0:
                l = m
            else:
                u = m
        roots.append((l,u))
    return roots


def small_inputs():
    # Sorted real lists minimize bottleneck by uncrossing.
    for k in range(1,41):
        x, y = (enclose(k,c) for c in (0,1))
        rev = [(-b,-a) for a,b in reversed(y)]
        for w in (y,rev):
            lower = max(max(a-d,c-b) for (a,b),(c,d) in zip(x,w))
            check(lower > 2**18//64, "spatial lower bound")
        upper = max(max(b-c,d-a) for (a,b),(c,d) in zip(x,y))
        check(upper < 2**18, "same-sign upper bound")
    print("40 dyadic pairs: 480 initial root brackets, both orientations, h^6/64 < d < h^6 PASS")


if __name__ == "__main__":
    records()
    clocks()
    small_inputs()
