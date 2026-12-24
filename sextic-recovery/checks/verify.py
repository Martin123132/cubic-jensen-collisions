"""S1. Exact characteristic-zero verifier, Python 3.10+, standard library only."""
from math import prod, factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Omit -O: the checks use assertions.")


class P(dict):
    """Integer polynomials. Each letter is a variable; sorted words are monomials."""

    def __init__(self, a=0):
        if isinstance(a, int):
            a = {"": a}
        if isinstance(a, str):
            a = {a: 1}
        super().__init__((k, v) for k, v in a.items() if v)

    def __add__(self, other):
        out = self.copy()
        for m, v in P(other).items():
            out[m] = out.get(m, 0) + v
        return P(out)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -v for m, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            return P({m: other*v for m, v in self.items()})
        out = {}
        for m, v in self.items():
            for n, w in other.items():
                k = "".join(sorted(m+n))
                out[k] = out.get(k, 0) + v*w
        return P(out)

    __rmul__ = __mul__

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        return prod([self]*k, start=P(1))

    def coeff(self, letter, i):
        return P({m.replace(letter, ""): v for m, v in self.items()
                  if m.count(letter) == i})

    def at(self, **values):
        return sum((prod((values.get(j, P(j)) for j in m), start=P(v))
                    for m, v in self.items()), P())

    def divide(self, scalar, letter=""):
        assert scalar and len(letter) <= 1
        assert all(letter in m and v % scalar == 0 for m, v in self.items())
        return P({m.replace(letter, "", 1): v//scalar for m, v in self.items()})


def record():
    # Apply exp(u D^2/2) by factorials, then take det of the matrix
    # of power sums of the six spatial roots. No division by root gaps.
    a, b, c, d, u = map(P, "abcdu")
    source = [P(1), P(), P(), 40*a, 90*b, 144*c, 40*a*a+120*d]
    heated = [P() for _ in source]
    for j, entry in enumerate(source):
        for k in range((6-j)//2 + 1):
            den = 2**k*factorial(k)*factorial(6-j-2*k)
            assert factorial(6-j) % den == 0
            heated[j+2*k] += (factorial(6-j)//den)*entry*u**k
    sums = [P(6)]
    for i in range(1, 11):
        val = sum((heated[j]*sums[i-j] for j in range(1, min(i, 7))), P())
        sums.append(-val - (i*heated[i] if i <= 6 else 0))
    det = {0: P(1)}
    for i in range(6):
        layer = {}
        for mask, part in det.items():
            for j in range(6):
                if mask & (1 << j):
                    continue
                nxt = mask | (1 << j)
                sign = (-1)**((mask >> (j+1)).bit_count())
                layer[nxt] = layer.get(nxt, P()) + sign*part*sums[i+j]
        det = layer
    leading = -prod(i**i for i in range(1, 7))
    assert not any(m.count("u") > 15 for m in det[63])
    R = [det[63].coeff("u", 15-i).divide(leading) for i in range(16)]
    assert R[:3] == [P(1), P(), P()]
    for i, row in enumerate(R):
        assert all(sum("abcd".index(j)+3 for j in m) == 2*i for m in row)
        assert row.at(a=-a, c=-c) == row
    return R


def certificates():
    data = {}
    for line in Path(__file__).with_name("identities.txt").read_text("ascii").splitlines():
        parts = line.split()
        if len(parts) == 2:
            key, den = parts
            assert key in ("first", "middle") and key not in data and int(den) > 0
            entries = {}
            data[key] = int(den), entries
        else:
            i, j, k, ell, v = map(int, parts)
            assert i in (6, 8, 9, 10) and min(j, k, ell) >= 0 and v
            assert (i, j, k, ell) not in entries
            entries[i, j, k, ell] = v
    return data


def verify_id(key, rows, variables, target):
    den, terms = certificates()[key]
    x, y, z = variables
    assert len(terms) == {"first": 88, "middle": 26}[key]
    lhs = sum((v*x**j*y**k*z**ell*rows[i] for (i, j, k, ell), v in terms.items()), P())
    assert lhs == den*target, key
    print(key, "identity:", len(terms), "terms; every integer coefficient matches")


def main():
    R = record()
    a, b, c, d = map(P, "abcd")
    assert R[3:7] == [20*a*a, -45*b*b, 180*a*a*b+72*c*c,
                      40*a**4-720*a*b*c-90*b**3-60*d*d]
    assert R[7] == 720*a**3*c+1440*a*a*b*b+720*a*c*d+360*b*b*d
    assert R[8].at(a=0, b=0) == 720*c*c*d
    assert R[9].at(a=0, b=0, c=0) == 80*d**3
    print("Hankel discriminant, weights, reflection, low rows and a=0: PASS")
    Q = [r.at(a=1) for r in R]
    # First switch. S=10l, z=10m, h=2w: invertible rescalings over Q.
    l, m, w = map(P, "lmw")
    S, z = 10*l, 10*m
    B = -20*l*m
    C = 5*(l+m)
    D = -1-(S+B**2)*w+z*w
    T = [r.at(b=B, c=C, d=D) for r in Q]
    delta = [v-v.at(m=-m) for v in T]
    assert not any(delta[:6]) and not delta[7]
    X, Y, H = 50*l**3, 40*l*m*m, 10*l*w
    F = {i: (S**k*delta[i]).divide(20*den, "m")
         for i, k, den in [(6,1,120), (8,2,180), (9,4,400), (10,3,720)]}
    assert F[6] == H**2*(Y+1)+H+3*X*(Y+4)
    verify_id("first", F, (X, Y, H), X)

    # Middle switch. y=4w, Z=c^2. The scaling avoids rational coefficients.
    y, Z = 4*w, c*c
    T = [r.at(d=-1-b*b*w+2*c*w) for r in Q]
    delta = [v-v.at(c=-c) for v in T]
    assert not any(delta[:6]) and not delta[7]
    G = {i: delta[i].divide(den, "c") for i, den in [(6,30),(8,90),(9,5),(10,90)]}
    assert G[6] == b*b*y*y-48*b+4*y
    assert G[8] == -3*b**3*y*y-96*b*b-40*b*y+8*y*Z
    verify_id("middle", G, (b, y, Z), P(1))

    # The real endpoint. These identities avoid choosing an approximate root.
    K = 7*y**6+5904*y**3-414720
    N = 72*y*(y**3-480)
    J = 49*y**9+77904*y**6+25608960*y**3-1791590400
    assert y*y*N*N-48*N*K+4*y*K*K == 4*y**4*J
    factor = 2*b*b*y**4+b*y**5-48*b*y**2+144*y**3-11520
    assert y*y*(8*y*G[9]-(4*y**3-1152)*G[8]) == 16*(K*b-N)+12*G[6]*factor
    assert 49*27**3+77904*27**2+25608960*27-1791590400 < 0
    assert 49*64**3+77904*64**2+25608960*64-1791590400 > 0
    assert 7*64**2+5904*64-414720 < 0
    print("Real pair: two polynomial identities and strict endpoint signs PASS")

    # Last switch. No branch is divided by b or c.
    G = [(r-r.at(d=-d)).divide(2, "d") for r in Q]
    assert not any(G[:7])
    assert G[7] == 360*(b*b+2*c) and G[8] == -360*(7*b-2*c*c)
    assert G[10] == 360*(13*b*b-18*b*c*c+20*c)
    assert G[9].at(b=0, c=0) == 80*(d*d+21)
    assert not G[11].at(b=0, c=0)
    assert G[12].at(b=0, c=0) == 5920*(d*d+21)-118560
    print("Last switch: rows 7-12 and the signed difference PASS")

    # Direct reduction of the whole record in Z[d]/(d^2+21).
    def reduced(r):
        return sum((v*(-21)**(len(m)//2)*d**(len(m)%2)
                    for m, v in r.at(b=0, c=0).items()), P())
    assert [reduced(r) for r in Q] == list(map(P, [
        1,0,0,20,0,0,1300,0,0,18000,0,0,164880-118560*d,0,0,-998784-4992*d]))
    print("Both full extremal records verified modulo d^2+21")


if __name__ == "__main__":
    main()
