"""Integer Sylvester controls and modular paired-source lifts. Standard library only."""
from math import comb, factorial, prod
from fractions import Fraction as Q


def check(ok, case):
    if not ok:
        raise ArithmeticError(case)


def determinant(rows):
    # Fraction-free with row pivoting. No invertibility hypothesis on a heat.
    sign, div = 1, 1
    for k in range(len(rows)-1):
        if not rows[k][k]:
            i = next((i for i in range(k+1, len(rows)) if rows[i][k]), None)
            if i is None:
                return 0
            rows[i], rows[k] = rows[k], rows[i]
            sign = -sign
        lead = rows[k]
        for row in rows[k+1:]:
            for j in range(k+1, len(row)):
                val = row[j]*lead[k]-row[k]*lead[j]
                row[j], rem = divmod(val, div)
                if rem:
                    raise ArithmeticError("nonexact elimination")
        div = lead[k]
    return sign*rows[-1][-1]


def normalized(f):
    n = len(f)-1
    g = [(n-j)*f[j] for j in range(n)]
    a = [[0]*j + f + [0]*(n-2-j) for j in range(n-1)]
    a += [[0]*j + g + [0]*(n-1-j) for j in range(n)]
    # The two powers of (-1)^M cancel.
    return Q(determinant(a), prod(j**j for j in range(1, n+1)))


def interpolate(values):
    # Equally spaced samples at u=0,...,M. Return descending coefficients.
    out, poly = [Q(0)]*len(values), [1]
    for j in range(len(out)):
        c = values[0]/factorial(j)
        for k, v in enumerate(poly):
            out[k] += c*v
        poly = [a-j*b for a, b in zip([0]+poly, poly+[0])]
        values = [b-a for a, b in zip(values, values[1:])]
    return out[::-1]


def exponential(n, u, a):
    # Direct multinomial extraction, neither the Euler nor the Hermite recursion.
    f = [0]*(n+1)
    for j in range(n//2+1):
        for k in range((n-2*j)//3+1):
            i = 2*j+3*k
            cnt = factorial(n)//(factorial(n-i)*factorial(j)*factorial(k)*2**j*3**k)
            f[i] += cnt*u**j*a**k
    return f


def shifted(f, d):
    return f[:-1]+[f[-1]+d]


def mixed(n, i, u, a):
    # [s d]D(A+sB+d) = [z^2](D(A+z(B+1))-D(A+z(B-1)))/2.
    # B is the tangent in log coordinate i. The retained coefficient never
    # needs a second-order term in A. The determinant has degree <= 2n-1.
    f = exponential(n, u, a)
    c = factorial(n)//(i*factorial(n-i))
    tangent = [0]*i+[c*v for v in exponential(n-i, u, a)]
    def delta(z):
        p = [x+z*v for x, v in zip(f, tangent)]
        return normalized(shifted(p, z))-normalized(shifted(p, -z))
    return sum(Q((-1)**(j+1)*comb(2*n, n+j), 2*j*j*comb(2*n, n)) *
               (delta(j)+delta(-j)) for j in range(1, n+1))


def exact():
    count = rows = 0
    for n in range(3, 10):
        M, a, t = comb(n, 2), -2, 3
        for i in range(4, n+1):
            c = interpolate([mixed(n, i, u+t, a) for u in range(M+1)])
            r = 2*n-i
            val = (-1)**(i-1)*comb(2*n-i-1, n-i)*a**(n-i)
            check(c[:r+1] == [0]*r+[val], (n, i, "logarithmic derivative"))
            check(c[r] != -val and c[r] != val*i, "sign and scale control")
            count += 1
            rows += r+1
        f = [exponential(n, u+t, a) for u in range(M+1)]
        diff = interpolate([normalized(shifted(p, 1))-normalized(shifted(p, -1)) for p in f])
        first = next(j for j, v in enumerate(diff) if v)
        check(first == (12 if n == 8 else 2*n-3), (n, "fixed centre", first))
        print(f"degree {n}: fixed-centre +/-1 first difference {first}", flush=True)
    print(f"signed mixed: {count} pivots, {rows} rational entries PASS", flush=True)


def mod_record(n, t, a, y, d, modulus):
    # Normalized odd part from a pair of ordinary integral discriminants.
    # Return the rows n,...,2n-3, modulo modulus/d, after division by 2d.
    M = comb(n, 2)
    scale = prod(j**j for j in range(1, n+1))
    weights = [0, 0, t, a]+y[::-1]
    factors = [factorial(n)//factorial(n-i) for i in range(n+1)]
    values = []
    for u in range(M+1):
        weights[2] = t+u
        b = [1]
        for i in range(1, n+1):
            b.append(sum(weights[j]*b[i-j] for j in range(1, i+1)) *
                     pow(i, -1, modulus) % modulus)
        f = [v*w % modulus for v, w in zip(b, factors)]
        val = (normalized(shifted(f, d))-normalized(shifted(f, -d))) * scale
        check(val.denominator == 1 and val.numerator % d == 0, "division")
        values.append(val.numerator//d * pow(2*scale, -1, modulus) % (modulus//d))
    out = interpolate([Q(v) for v in values])
    q = modulus//d
    c = [v.numerator*pow(v.denominator, -1, q) % q for v in out]
    check(not any(c[:n]), "early dependence")
    return c[n:2*n-2]


def lift(n, p, depth, must_move):
    # Independently recover the Jacobian by first differences of actual pairs.
    m, a, t = n-3, -2, 3
    def residual(y, k):
        return mod_record(n, t, a, y, p, p**(k+1))
    y = [0]*m
    init = residual(y, 3)
    check(any(init[:-1]) == must_move and all(v % (p*p) == 0 for v in init[:-1]),
          (n, "fixed centre profile at digit three"))
    cols = []
    for j in range(m):
        vals = residual([p*int(k == j) for k in range(m)], 2)
        check(all((v-w)%p == 0 for v, w in zip(vals, init)), (n, "increment"))
        col = [((v-w)//p)%p for v, w in zip(vals, init)]
        i = n-j
        pivot = (-1)**(i-1)*comb(n-1+j, j)*a**j % p
        check(not any(col[:j]) and col[j] == pivot != 0, (n, j, "modular pivot"))
        cols.append(col)
    for k in range(1, depth):
        v = residual(y, k+1)
        step = []
        for j in range(m):
            check(v[j] % p**k == 0, (n, j, k, "bad input lift"))
            rhs = v[j]//p**k + sum(x*cols[h][j] for h, x in enumerate(step))
            step.append(-rhs*pow(cols[j][j], -1, p) % p)
        y = [v+p**k*x for v, x in zip(y, step)]
    result = residual(y, depth)
    check(not any(result[:-1]) and result[-1]%p != 0 and any(y) == must_move, (n, "last digit"))
    motion = "moved" if any(y) else "stationary"
    print(f"degree {n}: centre {motion}, p={p}, {m} mod pivots, {depth-1} lifts; "
          f"agreement through row {2*n-4} mod p^{depth+1}; "
          f"row {2*n-3} quotient mod p: {result[-1]%p} PASS", flush=True)


if __name__ == "__main__":
    exact()
    for degree in (8, 9, 10, 11):
        lift(degree, 107, 6, must_move=(degree != 9))
