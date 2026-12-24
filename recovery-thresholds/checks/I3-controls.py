"""Independent exact controls: integer heat evaluations and rational interpolation."""
from fractions import Fraction as Q
from math import comb, factorial as fac, prod


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def determinant(rows):
    # Pivoted fraction-free elimination; every division must be exact.
    sign, div = 1, 1
    N = len(rows)
    for k in range(N - 1):
        pivot = next((i for i in range(k, N) if rows[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            sign = -sign
        a, d = rows[k], rows[k][k]
        for row in rows[k+1:]:
            v = row[k]
            for i in range(k+1, N):
                row[i], rem = divmod(d*row[i] - v*a[i], div)
                require(rem == 0, "non-exact Bareiss step")
        div = d
    return sign * rows[-1][-1]


def disc(b, u):
    n = len(b) - 1
    f = [0]*(n+1)
    for i, v in enumerate(b):
        for k in range((n-i)//2 + 1):
            c = fac(n-i) // (fac(n-i-2*k) * 2**k * fac(k))
            f[i+2*k] += v*c*u**k
    g = [(n-i)*f[i] for i in range(n)]
    A = [[0]*i + f + [0]*(n-2-i) for i in range(n-1)]
    A += [[0]*i + g + [0]*(n-1-i) for i in range(n)]
    return (-1)**comb(n, 2) * determinant(A)


def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return r


def interpolate(values):
    # Nodes 0,...,M. Newton forward differences, low powers first.
    p, basis = [Q(0)]*len(values), [1]
    for i in range(len(values)):
        for j, x in enumerate(basis):
            p[j] += Q(x * values[0], fac(i))
        values = [y-x for x, y in zip(values, values[1:])]
        basis = mul(basis, [-i, 1])
    return p


def column(b, j):
    n = len(b)-1
    M = comb(n, 2)
    top = (-1)**M * prod(i**i for i in range(1, n+1))
    # At each time the spatial Sylvester determinant has parameter
    # degree at most 2n-1. Differentiate its 2n+1 node interpolant at 0.
    weights = [Q((-1)**(s+1)*comb(2*n, n+s), s*comb(2*n, n))
               for s in range(1, n+1)]
    values = []
    for u in range(M+1):
        def at(s):
            c = b.copy()
            c[j] += s
            return disc(c, u)
        values.append(sum(w*(at(s)-at(-s)) for s, w in enumerate(weights, 1))/top)
    return interpolate(values)[::-1]


def log_coordinates(b):
    n = len(b)-1
    v = [Q(c * fac(n-i), fac(n)) for i, c in enumerate(b)]
    v[0] = 0
    k, power = [Q(0)]*(n+1), [1]
    for i in range(1, n+1):
        power = mul(power, v)[:n+1]
        for j in range(1, n+1):
            k[j] += Q(j*(-1)**(i+1), i)*power[j]
    return k


def source(n, t, a):
    b = []
    for i in range(n+1):
        v = Q(0)
        for m in range(i//2+1):
            l, rem = divmod(i-2*m, 3)
            if not rem:
                v += Q(fac(n)*t**m*a**l,
                       fac(n-i)*2**m*3**l*fac(m)*fac(l))
        require(v.denominator == 1, "nonintegral source")
        b.append(int(v))
    return b


def rank(rows):
    # Exact elimination of the sampled columns; no pivot locations assumed.
    rows = [list(row) for row in rows]
    if not rows:
        return 0
    k = 0
    for j in range(len(rows[0])):
        index = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if index is None:
            continue
        rows[index], rows[k] = rows[k], rows[index]
        for i in range(k+1, len(rows)):
            if rows[i][j]:
                s = rows[i][j] / rows[k][j]
                rows[i] = [c-s*d for c, d in zip(rows[i], rows[k])]
        k += 1
    return k


def main():
    prefixes = 0
    checks9 = checks11 = nonzero = total = 0
    for n in range(3, 9):
        M = comb(n, 2)
        top = (-1)**M * prod(i**i for i in range(1, n+1))
        raw = [1, 0]+[(-1)**i*(i*i+3*n+2) for i in range(2, n+1)]
        cases = [(raw, None)] + [(source(n, t, a), a)
                                 for t, a in [(0, 1), (4, -3), (-1, 0)]]
        for b, a in cases:
            base = interpolate([disc(b, u) for u in range(M+1)])
            require(base[-1] == top, (n, "leading coefficient"))
            k = log_coordinates(b)
            columns = []
            for j in range(2, n+1):
                c = column(b, j)
                total += 1
                columns.append(c[1:])
                if j >= 3:
                    expect = [0]*j + [(-1)**(j-1)*k[j]]
                    require(c[:j+1] == expect, (9, n, j, b))
                    checks9 += j+1
                if a is not None:
                    d = j-2
                    value = comb(2*d, d)//(d+1)*a**d
                    pivot = 2*j-3
                    require(c[:pivot+1] == [0]*pivot+[value], (11, n, j, b))
                    checks11 += pivot+1
                    nonzero += int(value != 0)
            if a:
                rows = list(zip(*columns))
                for length in range(M+1):
                    require(rank(rows[:length]) == min(n-1, (length+1)//2),
                            ("rank", n, length, a))
                    prefixes += 1
        print(f"degree {n}: {M+1} heat nodes x {2*n+1} coefficient nodes; PASS")
    print(f"Exact prefix ranks including length zero: {prefixes} PASS")
    print(f"{total} exact columns; (9): {checks9} entries; (11): {checks11} entries, "
          f"{nonzero} nonzero pivots; 24 leading constants; PASS")


if __name__ == "__main__":
    main()
