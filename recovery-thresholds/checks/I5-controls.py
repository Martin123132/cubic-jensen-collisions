"""Exact controls using ordinary heat, Bezout matrices and integer interpolation.
No Lean recurrence, algebraic root choices or external packages required.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial as fac, prod


def check(test, tag):
    if not test:
        raise ArithmeticError(tag)


def det(A):
    # Bareiss elimination. A singular matrix represents a genuine collision.
    sign, den = 1, 1
    for i in range(len(A)-1):
        pivot = A[i]
        if not pivot[i]:
            j = next((k for k in range(i+1, len(A)) if A[k][i]), None)
            if j is None:
                return 0
            A[i], A[j] = A[j], A[i]
            pivot, sign = A[i], -sign
        for b in A[i+1:]:
            for j in range(i+1, len(b)):
                b[j], rem = divmod(b[j]*pivot[i]-pivot[j]*b[i], den)
                check(not rem, 'Bezout elimination')
        den = pivot[i]
    return sign*A[-1][-1]


def disc(b, u):
    n = len(b)-1
    f = [0]*(n+1)
    for i, y in enumerate(reversed(b)):
        for k in range(i//2+1):
            f[i-2*k] += y*(fac(i)//(fac(i-2*k)*fac(k)*2**k))*u**k
    g = [i*f[i] for i in range(1, n+1)]+[0]
    # (f(x) g(y) - g(x) f(y)) / (x-y) for g=f'.
    A = [[0]*n for _ in range(n)]
    for i in range(n+1):
        for j in range(i):
            c = f[i]*g[j]-f[j]*g[i]
            for k in range(i-j):
                A[i-1-k][j+k] += c
    return det(A)


def interpolate(values):
    # Ascending monomials from forward differences at the integers.
    ans, base = [Q(0)]*len(values), [1]
    for j in range(len(ans)):
        a = Q(values[0], fac(j))
        for k, c in enumerate(base):
            ans[k] += c*a
        base = [x-j*y for x, y in zip([0]+base, base+[0])]
        values = [v-u for u, v in zip(values, values[1:])]
    return ans


@lru_cache(None)
def record(b):
    n = len(b)-1
    m = comb(n, 2)
    lead = (-1)**m*prod(i**i for i in range(1, n+1))
    c = interpolate([disc(b, u) for u in range(m+1)])
    check(c[-1] == lead, ('normalization', n))
    check(sum(x*(-2)**i for i, x in enumerate(c)) == disc(b, -2), 'extra heat')
    return tuple(x/lead for x in c[::-1])


def source(log):
    # Direct exponential expansion, enumerating the integer partitions.
    n = len(log)-1
    b = [0]*(n+1)
    def visit(j, length, numerator, denominator):
        if j > n:
            q, r = divmod(fac(n)*numerator, fac(n-length)*denominator)
            check(not r, 'multinomial')
            b[length] += q
            return
        for k in range((n-length)//j+1):
            if k and not log[j]:
                break
            visit(j+1, length+j*k, numerator*log[j]**k, denominator*fac(k)*j**k)
    visit(2, 0, 1, 1)
    return tuple(b)


def reflect(b):
    return tuple((-1)**j*x for j, x in enumerate(b))


def all_supports():
    total = shifts = tests = passes = fails = 0
    for n in range(3, 9):
        m = comb(n, 2)
        for mask in range(1 << (n-2)):
            k = [0, 0, mask%5-2]+[(j-1)*(-1)**j if mask >> (j-3) & 1 else 0
                                 for j in range(3, n+1)]
            b = source(k)
            c = record(b)
            total += 1
            t, a = k[2:4]
            check(c[1] == b[2] == m*t and c[2] == comb(m, 2)*t**2, 'low rows')
            recovered = (c[3]-comb(m, 3)*t**3)/comb(n, 3)
            check(recovered == a*a, 'readout')
            check(record(reflect(b)) == c, 'reflection')
            canonical = record(source(k[:4]+[0]*(n-3)))
            check((c[1:2]+c[3:n+1] == canonical[1:2]+canonical[3:n+1]) ==
                  (not any(k[4:])), 'promised vs general input')
            if not any(k[3:]):
                check(c == tuple(comb(m, r)*t**r for r in range(m+1)), 'pure shift')
            shifted = b[:-1]+(0 if b[-1] else 1,)
            check(shifted not in (b, reflect(b)), 'constant branch')
            check(record(shifted)[:n] == c[:n], 'prefix sharpness')
            shifts += 1
            active = [j for j in range(3,n+1) if k[j]]
            unique = (not active) or (len(active) == 1 and active[0]%2 == 1)
            passes += unique
            fails += not unique
            for j in range(3, n+1):
                # Vary both the slot and every later slot.
                changed = k[:j]+[k[j]+1]+[7]*(n-j)
                D = record(source(changed))
                weight = Q((-1)**(j-1)*fac(n), 2*j*fac(n-j))
                check(c[:j] == D[:j] and D[j]-c[j] == weight*(changed[j]**2-k[j]**2),
                      ('quadratic', n, mask, j))
                tests += 1
            if not unique:
                # At least one sign switch is neither equality nor reflection
                # on the partial polynomial. Later rows are NOT assumed equal.
                j = active[0] if active[0]%2 == 0 else active[1]
                alt = source(k[:j]+[-k[j]]+k[j+1:])
                check(alt[:j+1] not in (b[:j+1], reflect(b)[:j+1]), 'switch')
                check(record(alt)[:j+1] == c[:j+1], 'matched switch row')
    print(f'{total} supports, {passes} sparse, {fails} sign switches, {shifts} shorter controls PASS')
    print(f'{tests} exact quadratic comparisons with free tails PASS')


def switches():
    b = (1, 0, 0, 20, 60, 96)
    other = (1, 0, 0, 20, -60, 144)
    failed = (1, 0, 0, 20, -60, 96)
    check(b == source([0, 0, 0, 1, 2, 4]), 'source')
    check(other == source([0, 0, 0, 1, -2, 6]), 'repaired source')
    c, d, e = map(record, (b, other, failed))
    check(other not in (b, reflect(b)), 'integer repair')
    check(c[:6] == d[:6] == (1, 0, 0, 10, -60, 312) and c[6] != d[6], 'completed row')
    check(c[:5] == e[:5] and e[5] != c[5], 'unrepaired row')
    print('quintic integer repair: c5', e[5], '->', d[5], '; split at c6:', c[6], d[6], 'PASS')

    # Sign switch at 4 from -1 to 1, keeping kappa_3=1. Continue to
    # kappa_5=3i. Evaluate the entire record at z=3i by reducing modulo
    # z^2+9. The degree in the constant slot is <=4 (f prime is fixed).
    original = source([0, 0, 0, 1, -1, 1])
    c = record(original)
    rows = [record(source([0, 0, 0, 1, 1, z])) for z in range(6)]
    check(rows[1][5] != c[5], 'nonreal control')
    for r, vals in enumerate(zip(*rows)):
        coeff = interpolate(vals[:5])
        check(sum(q*5**j for j, q in enumerate(coeff)) == vals[5], 'extra displacement')
        if r == 5:
            check(coeff == [60, 0, 12, 0, 0] and c[r] == -48, 'forced square -9')
        re = sum(x*(-9)**(j//2) for j, x in enumerate(coeff) if j%2 == 0)
        im = sum(x*3*(-9)**(j//2) for j, x in enumerate(coeff) if j%2 == 1)
        if r <= 5:
            check((re, im) == (c[r], 0), 'Gaussian-integer repair')
        if r == 6:
            check(im != 0, 'nonreal later row')
    print('quintic complex repair: required square -9; rows 1-5 agree and row 6 is nonreal PASS')


def sextic():
    # kappa_2 is zero. Flip kappa_4, then repair both later quadratics.
    def case(log):
        b = source([0, 0, 0]+log)
        return b, record(b)
    b, x = case([1, 4, 4, 38])
    _, y = case([1, -4, 4, 38])
    _, z = case([1, -4, 6, 38])
    d, q = case([1, -4, 6, 46])
    check(x[:5] == y[:5] and x[5] != y[5], 'slot 4 switch')
    check(x[:6] == z[:6] and x[6] != z[6], 'slot 5 repair')
    check(x[:7] == q[:7] and x != q and d not in (b, reflect(b)), 'slot 6 repair')
    # Keep kappa_3 fixed, flip kappa_5, then repair kappa_6.
    b, x = case([1, 1, 1, 1])
    _, y = case([1, 1, -1, 1])
    d, z = case([1, 1, -1, 5])
    check(x[:6] == y[:6] and x[6] != y[6], 'odd switch')
    check(x[:7] == z[:7] and x != z and d not in (b, reflect(b)), 'odd repair')
    print('sextic two successive repairs and odd sign switch with earlier odd slot fixed PASS')


if __name__ == '__main__':
    all_supports()
    switches()
    sextic()
