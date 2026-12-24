"""S2 controls. No Lean output or row tables are read. Python 3.10+, standard library."""
from math import factorial, isqrt, prod

if not __debug__:
    raise SystemExit("Do not use -O: controls use assertions.")

NORMAL = -prod(j**j for j in range(1, 7))
assert NORMAL == -4031078400000


def hot(p, u):
    # Ascending coefficients. Evaluate exp(u D^2/2) from its factorial definition.
    return [sum(p[k] * (factorial(k) // (factorial(i) * factorial(j) * 2**j)) * u**j
                for j in range((6-i)//2+1) for k in [i+2*j]) for i in range(7)]


def sylvester(p):
    d = [i*p[i] for i in range(1, 7)]
    return [[0]*j + f[::-1] + [0]*(10-j-len(f)+1)
            for f in (p, d) for j in range(12-len(f))]


def quad_det(mat):
    # Determinant by subsets, with entries in Z[v]/(v^2+21).
    assert len(mat) == 11 and all(len(row) == 11 for row in mat)
    state = {0: (1, 0)}
    for row in mat:
        nxt = {}
        for mask, (a, b) in state.items():
            for i, entry in enumerate(row):
                if not entry or (mask >> i) & 1:
                    continue
                c, d = entry if isinstance(entry, tuple) else (entry, 0)
                sign = -1 if (mask >> i).bit_count() % 2 else 1
                key = mask | (1 << i)
                r, s = nxt.get(key, (0, 0))
                nxt[key] = r + sign*(a*c - 21*b*d), s + sign*(a*d + b*c)
        state = nxt
    return state.get(2047, (0, 0))


def exceptional():
    checks = 0
    for sign in (-1, 1):
        for shift, scale, mirror in [(0, 1, 1), (-13, -2, -1), (17, 3, 1)]:
            for u in range(-7, 9):
                p = hot([40*scale**6, 0, 0, 40*scale**3*mirror, 0, 0, 1], u+shift)
                mat = sylvester(p)
                for i in range(5):
                    mat[i][i+6] = p[0], sign*120*scale**6
                actual = quad_det(mat)
                x, w = u+shift, scale**2
                a = (x**15 + 20*w**3*x**12 + 1300*w**6*x**9 + 18000*w**9*x**6
                     + 164880*w**12*x**3 - 998784*w**15)
                b = sign*(-118560*w**12*x**3 - 4992*w**15)
                # The discriminant is (-1)^15 times the monic resultant.
                assert actual == (-NORMAL*a, -NORMAL*b)
                checks += 1
    print("Exact quadratic determinant samples:", checks, "PASS")


def det_mod(mat, p):
    v = 1
    for i in range(len(mat)):
        j = next((j for j in range(i, len(mat)) if mat[j][i] % p), None)
        if j is None:
            return 0
        if j != i:
            mat[i], mat[j] = mat[j], mat[i]
            v = -v
        v = v*mat[i][i] % p
        inv = pow(mat[i][i], -1, p)
        for j in range(i+1, len(mat)):
            m = mat[j][i]*inv % p
            for h in range(i, len(mat)):
                mat[j][h] = (mat[j][h]-m*mat[i][h]) % p
    return v


def prefix_difference(f, g, p, expected=None):
    def record_at(h, u):
        return -det_mod(sylvester(hot(h, u)), p)*pow(NORMAL, -1, p) % p
    vals = [(record_at(f, u) - record_at(g, u)) % p for u in range(16)]
    if expected is not None:
        # Table from a separate symbolic discriminant of each shifted pair.
        for u, got in enumerate(vals):
            want = 0
            for h in expected:
                want = (u*want+h) % p
            assert got == want
    for deg in range(15, -1, -1):
        if not any(vals):
            return deg+1
        vals = [(b-a) % p for a, b in zip(vals, vals[1:])]
    return 0


def real_family():
    # Independent specializations of the two signed real inputs over finite fields.
    primes = [p for p in range(101, 2000) if all(p % k for k in range(2, isqrt(p)+1))]
    checked = negative = 0
    delayed = []
    mod1069 = {541: (463, 127, 633, 740, 968), 559: (804, 848, 659, 673, 362),
               1038: (341, 822, 727, 387, 387)}
    for p in primes:
        squares = {c*c % p: c for c in range(1, (p+1)//2)}
        for y in range(1, p):
            if (49*y**9 + 77904*y**6 + 25608960*y**3 - 1791590400) % p:
                continue
            k = 7*y**6+5904*y**3-414720
            if not k % p:
                continue
            b = 72*y*(y**3-480)*pow(k, -1, p) % p
            z = (3*b**3*y**2+96*b*b+40*b*y)*pow(8*y, -1, p) % p
            if z not in squares:
                continue
            c = squares[z]
            pair = []
            for s in [c, -c]:
                d = (-4-b*b*y+2*s*y)*pow(4, -1, p) % p
                pair.append(hot([40+120*d, 144*s, 90*b, 40, 0, 0, 1], -100))
            f, g = pair
            first = prefix_difference(f, g, p, mod1069[y] if p == 1069 else None)
            if 5290236002304 % p:
                assert first == 10
                checked += 1
            else:
                # The integer on the right of the middle certificate vanishes here.
                delayed.append((p, y, b, c, first))
            g[4] += 1
            assert prefix_difference(f, g, p) == 1
            negative += 1
    assert delayed == [(1069, 541, 743, 337, 11), (1069, 559, 827, 456, 11),
                       (1069, 1038, 568, 119, 11)]
    assert checked == 154 and negative == 157
    print("Characteristic 1069 controls first differing at eleven:", len(delayed), "PASS")
    print("Shifted signed pairs first differing at ten:", checked, "PASS")
    print("Altered quartic coefficients detected at one:", negative, "PASS")


if __name__ == "__main__":
    exceptional()
    real_family()
