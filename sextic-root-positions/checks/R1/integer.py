"""R1 cross-check. Integers only, no CAS or input files; low coefficients first."""
from math import prod


def test(ok):
    if not ok:
        raise ArithmeticError("failed exact comparison")


def det(rows):
    a = [v[:] for v in rows]
    prev = sign = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            k = next((k for k in range(i+1, len(a)) if a[k][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k], r = divmod(a[i][i]*a[j][k]-a[j][i]*a[i][k], prev)
                test(r == 0)
        prev = a[i][i]
    return sign*a[-1][-1]


def disc(a, t):
    # Heat monomials H_(j+1) = x H_j + j t H_(j-1).
    n = len(a)-1
    test(a[n] == 1)
    last, cur = [0]*(n+1), [1]+[0]*n
    b = [0]*(n+1)
    for j, v in enumerate(a):
        b = [w+v*u for w, u in zip(b, cur)]
        last, cur = cur, [x+j*t*y for x, y in zip([0]+cur[:-1], last)]
    # The Hankel matrix is V V^T, not V V^*.
    ps = [n]
    for j in range(1, 2*n-1):
        total = sum(b[n-i]*ps[j-i] for i in range(1, min(n, j-1)+1))
        if j <= n:
            total += j*b[n-j]
        ps.append(-total)
    return det([ps[i:i+n] for i in range(n)])


def interp(values):
    d = len(values)
    a = values[:]
    for j in range(1, d):
        for i in range(d-1, j-1, -1):
            a[i], r = divmod(a[i]-a[i-1], j)
            test(r == 0)
    p = [a[-1]]
    for i in range(d-2, -1, -1):
        p = [x-i*y for x, y in zip([0]+p, p+[0])]
        p[0] += a[i]
    return p


def val(p, t):
    z = 0
    for c in reversed(p):
        z = z*t+c
    return z


def deriv(p):
    return [i*p[i] for i in range(1, len(p))]


def unit(f, g):
    # Sylvester determinant nonzero mod 101 proves coprimality over Q.
    m, n = len(f)-1, len(g)-1
    test(f[-1]*g[-1] % 101)
    mat = []
    for p, rows in ((f, n), (g, m)):
        for j in range(rows):
            mat.append([0]*j+list(reversed(p))+[0]*(rows-1-j))
    u = det(mat) % 101
    test(u != 0)
    return u


def outer(h):
    q = [h**5, 4*h**4, 0, -5*h**2, 0, 1]
    return [b-a for a, b in zip(q+[0], [0]+q)]


def quintic_brackets():
    # Isolate all five roots by sign alone; increasing real matching is optimal.
    m = 1 << 24
    def eval_scaled(k):
        return k*(k*k-m*m)*(k*k-4*m*m)+m**5
    limits = [k*m//2 for k in [-6, -3, -1, 1, 3, 6]]
    boxes = []
    for l, r in zip(limits, limits[1:]):
        test(eval_scaled(l)*eval_scaled(r) < 0)
        while r-l > 1:
            mid = (l+r)//2
            if eval_scaled(l)*eval_scaled(mid) < 0:
                r = mid
            else:
                l = mid
        test(eval_scaled(l)*eval_scaled(r) < 0)
        boxes.append((l, r))
    sums = [(a+c, b+d) for (a, b), (c, d) in zip(boxes, boxes[::-1])]
    test(all(l*r > 0 for l, r in sums))
    lo = max(min(abs(l), abs(r)) for l, r in sums)
    hi = max(max(abs(l), abs(r)) for l, r in sums)
    test(0 < lo < hi)
    print("Cluster matching d0 strictly between", lo, "and", hi, "divided by", m)


def main():
    # Every monomial of the sextic discriminant has weight 30, t has weight 2.
    by_h = [interp([disc(outer(i), j) for i in range(31)]) for j in range(16)]
    d = [interp(list(col)) for col in zip(*by_h)]
    for i, row in enumerate(d):
        for j, v in enumerate(row):
            test(not v or 20 <= i+2*j <= 30)
    for h in (-4, -1, 31):
        for t in (-3, -1, 16, 17):
            test(val([val(row, t) for row in d], h) == disc(outer(h), t))
    R = d[0][10:]
    test(R == [-86400000*v for v in [-1, 30, -435, 3780, -19440, 46656]])
    test(not any(d[1]+d[3]) and d[5] == [0]*10+[518400000]+[0]*5)
    A, L, B = [[d[k-2*i][i] for i in range(1+k//2)] for k in (20, 21, 23)]
    test(not any(L))
    test(A == interp([disc([1, 4, 0, -5, 0, 1], j) for j in range(11)]))
    test(A[0] == 38569)
    test(B == [0, 0]+[-500*v for v in [261, 1652, -12640, 25380, -21600, 7200]]+[0]*4)
    B = B[:8]
    print("Inverse: 496 integer grid samples + 12 external checks; weights 20..30")
    print("A ascending:", *A)
    print("Sylvester mod 101 (R,R'), (A,A'), (A,B):",
          unit(R, deriv(R)), unit(A, deriv(A)), unit(A, B))
    quintic_brackets()
    for c in (1, 2):
        d1 = interp([disc([c, c, 0, 0, 0, 0, 1], j) for j in range(16)])
        v = unit(d1, deriv(d1))
        for t in range(16):
            test(disc([c, 0, 0, 0, 0, 0, 1], t) ==
                 -46656*(15*t**3+c)*(2400*t**6-80*c*t**3-c**2)**2)
        for h in (-2, -1, 1, 3):
            for s in range(-8, 8):
                a = [-15+c*h**6, c*h**6, 45, 0, -15, 0, 1]
                b = [c, c*h, 0, 0, 0, 0, 1]
                test(disc(a, 1+h*h*s) == h**30*disc(b, s))
        print("Forward c =", c, "64 scaling probes, 16 limit values; Sylvester mod 101:", v)
    print("Integer cross-check PASS")


if __name__ == "__main__":
    main()
