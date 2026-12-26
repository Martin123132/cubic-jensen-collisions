"""Private R6 checks. Only Python standard-library integer operations."""
from itertools import permutations
from math import factorial, prod
from random import Random

rng = Random(182347)


def check(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def polynomial(roots):
    a = [1]
    for r in roots:
        a = [b-r*c for b,c in zip([0]+a, a+[0])]
    return a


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


def records():
    evaluations = degrees = scaled = collapses = 0
    for n in range(2,11):
        N = n*(n-1)//2
        lead = (-1)**N * prod(j**j for j in range(1,n+1))
        u = [rng.randint(-4,4) for _ in range(n)]
        v = [rng.randint(-4,4) for _ in range(n)]
        u[-1] = u[0]
        # Four times the straight segment, avoiding floating point entirely.
        for k in range(5):
            roots = [(4-k)*x+k*y for x,y in zip(u,v)]
            f = polynomial(roots)
            vals = []
            for t in range(-2,N+1):
                p = exponential(f,t)
                q = recurrence(f,t)
                d = hankel(q)
                check(p == q and resultant_discriminant(p) == d, "record specialization")
                vals.append(d)
                evaluations += 1
                if -1 <= t <= 2:
                    for c in (-3,-1,2):
                        h = recurrence(polynomial([c*x for x in roots]),c*c*t)
                        check(h == [w*c**(n-i) for i,w in enumerate(p)], "spatial power")
                        check(hankel(h) == d*c**(2*N), "time power")
                        scaled += 1
            for j in range(N):
                vals = [b-a for a,b in zip(vals,vals[1:])]
            check(vals == [factorial(N)*lead]*3, "signed top difference")
            degrees += 1
        for a in (-3,0,5):
            f = exponential([0]*n+[1],-a)
            for t in range(-5,9):
                check(hankel(recurrence(f,t)) == lead*(t-a)**N, "coincident record")
                collapses += 1
    print("Direct exponential / Hermite; Sylvester / Newton-Hankel:", evaluations)
    print("Degree and signed leading differences, degrees 2..10:", degrees)
    print("Reflection and signed dilation rows:", scaled)
    print("Complete time collapses, multiplied with all time samples:", collapses)


def bottleneck2(a,b,wx=1,wy=1):
    costs = [[wx*(x-u)**2+wy*(y-v)**2 for u,v in b] for x,y in a]
    return min(max(costs[i][j] for i,j in enumerate(perm))
               for perm in permutations(range(len(b))))


def quartics():
    # F_r = X^4+4r^4. Spatial locations are (+/-1 +/- i)r.
    # Record = 16(3t^2+4r^4)(24t^2-16r^4)^2.
    # Time coordinates below have units sqrt(2/3), 2i/sqrt(3).
    def roots(r):
        return [(i*r,j*r) for i in (-1,1) for j in (-1,1)]

    def times(r):
        a = r*r
        return [(a,0),(-a,0)]*2+[(0,a),(0,-a)]

    cases = 0
    for r in range(11):
        for t in range(-4,5):
            p = exponential([4*r**4,0,0,0,1],t)
            check(hankel(p) == 16*(3*t*t+4*r**4)*(24*t*t-16*r**4)**2,"quartic record")
        for s in range(11):
            check(bottleneck2(roots(r),roots(s)) == 2*(r-s)**2, "quartic roots")
            check(bottleneck2(times(r),times(s),2,4) == 4*(r*r-s*s)**2,"quartic times")
            cases += 1
    print("Exact quartic costs with repeated times, including total collapse:",cases)
    print("Six-time permutations compared:",cases*factorial(6))
    left = [(0,0)]*3+[(1,0)]*3
    right = [(0,0)]*2+[(1,0)]*4
    check(set(left)==set(right) and bottleneck2(left,right)==1, "support-only error")
    print("Synthetic coincident-support / unequal-multiplicity negative control: PASS")


def quadratics():
    # For two complex roots, four times the collision time is the
    # complex square of the gap. No absolute value before squaring.
    def gap4(pair):
        (x,y),(u,v) = pair
        return (x-u)**2-(y-v)**2, 2*(x-u)*(y-v)

    def norm2(z):
        return z[0]**2+z[1]**2

    def whole_sign(a,b):
        return min(bottleneck2(a,b),bottleneck2(a,[(-x,-y) for x,y in b]))

    a = [(1,0),(2,0)]
    b = [(1,0),(-2,0)]
    check(sorted(map(norm2,a)) == sorted(map(norm2,b)) and
          whole_sign(a,b) == 4 and gap4(a) == (1,0) and gap4(b) == (9,0),
          "independent signs would lose a collision-time difference of two")
    check(gap4([(0,1),(0,-1)]) == (-4,0),"norm-square substitution")
    print("Forbidden per-root reflection and squared-norm controls: PASS")
    for i in range(2000):
        a = [(rng.randrange(-12,13),rng.randrange(-12,13)) for _ in range(2)]
        b = [(rng.randrange(-12,13),rng.randrange(-12,13)) for _ in range(2)]
        if i%7 == 0:
            b[1] = b[0]
        if i%11 == 0:
            b = [(-x,-y) for x,y in reversed(a)]
        x,y = gap4(a)
        u,v = gap4(b)
        radius2 = max(map(norm2,a+b))
        check((x-u)**2+(y-v)**2 <= 64*radius2*whole_sign(a,b), "quadratic T <= 2 R d")
    print("Exact Gaussian quadratic pairs with both global signs:",2000)


if __name__ == "__main__":
    records()
    quartics()
    quadratics()
