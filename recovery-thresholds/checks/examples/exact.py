"""I1. Exact discriminants over Z[x,u,z]. Requires python-flint 0.9.0."""
from fractions import Fraction as Q
from math import comb, factorial as fac, prod
from random import Random
import flint

if not __debug__:
    raise SystemExit("Run without -O.")
flint.ctx.threads = 1
x, u, z = flint.fmpz_mpoly_ctx.get(("x", "u", "z")).gens()


def heat(m):
    return sum(comb(m, 2*k) * (fac(2*k)//(2**k*fac(k))) * x**(m-2*k)*u**k
               for k in range(m//2+1))


def fall(n, i):
    return fac(n)//fac(n-i)


def cube(n, a):
    # Direct coefficient formula; no collision or ratio recurrence.
    return sum((fall(n, 3*k)//(3**k*fac(k))) * a**k * H[n-3*k]
               for k in range(n//3+1))


def lc(n):
    return (-1)**(n*(n-1)//2) * prod(i**i for i in range(1,n+1))


def disc(F):
    return F.discriminant("x")


def rows(n, D, order):
    size = n*(n-1)//2
    return {size-m: Q(int(v), lc(n)) for (_, m, s), v in D.to_dict().items()
            if s == order and v}


def logcoeffs(n, b):
    # Independent logarithmic derivative: B' = (sum kappa_j Z^(j-1)) B.
    B = [Q(t, fall(n,i)) for i,t in enumerate(b)]
    k = [Q(0)]
    for i in range(1,n+1):
        k.append(i*B[i] - sum(k[j]*B[i-j] for j in range(1,i)))
    return k


def test_cubic(n, a, shift):
    N = n*(n-1)//2
    A = [cube(i, a) for i in range(n+1)]
    # Translation by the same heat on the base and all directions.
    def move(F):
        return F.compose(x, u+shift, z)
    F = move(A[n])
    D = disc(F)
    assert rows(n,D,0)[0] == 1
    assert rows(n,D,0).get(1,0) == N*shift
    d = disc(F+z)
    for j in range(2,n+1):
        E = disc(F+z*move(H[n-j]))
        grad = rows(n,E,1)
        pivot = 2*j-3
        expected = comb(2*j-4,j-2)//(j-1)*a**(j-2)
        assert min(grad) == pivot and grad[pivot] == expected, (n,a,j,grad)
        if j >= 3:
            delta = rows(n,E-D,2)
            assert min(delta) == j
            assert delta[j] == Q((-1)**(j-1)*j,2*fall(n,j))
            assert not any(N-m <= j and k > 2 for _,m,k in E.to_dict())
        if j >= 4:
            # Polarize in the physical constant and the LOG coordinate kappa_j.
            V = (fall(n,j)//j)*move(A[n-j])
            mixed = rows(n,disc(F+z*(1+V))-disc(F+z*V)-d,2)
            pos = 2*n-j
            val = (-1)**(j-1)*comb(2*n-j-1,n-j)*a**(n-j)
            assert min(mixed) == pos and mixed[pos] == val, (n,a,j,mixed)
    return n-1, max(n-3,0)


def test_general(n, rng):
    b = [1,0] + [rng.randint(-9,9) for _ in range(n-1)]
    F = sum(v*H[n-i] for i,v in enumerate(b))
    k = logcoeffs(n,b)
    D = disc(F)
    N = n*(n-1)//2
    assert rows(n,D,0).get(1,0) == b[2]
    for j in range(3,n+1):
        E = disc(F+z*H[n-j])-D
        assert not any(N-m < j or (N-m == j and s>2)
                       for (_,m,s) in E.to_dict())
        assert rows(n,E,1).get(j,0) == (-1)**(j-1)*k[j]
        assert rows(n,E,2)[j] == Q((-1)**(j-1)*j,2*fall(n,j))
    return n-2


def controls():
    # Negative tests: the wrong conventions make concrete predictions.
    F = cube(8,-2)
    assert rows(8,disc(F+z*H[3]),1)[7] == -40  # not +5 or +40
    assert rows(8,disc(F+z*H[4]),1)[5] == 8    # not Catalan without scale
    assert rows(8,disc(F+z*H[4]),1)[5] != rows(8,disc(F+z*H[4]),2).get(5)
    # Lower prefix cannot detect changing the constant; a mirror pair, by
    # contrast, is indistinguishable even with the entire record.
    for n in range(3,13):
        f = cube(n,1)
        assert disc(f) == disc(cube(n,-1))
        assert min(rows(n,disc(f+1)-disc(f),0)) == n
    # Away from cubic: the last quadratic really does have two choices.
    F = cube(6,1)
    assert min(rows(6,disc(F+1)-disc(F-1),0)) == 9
    # For n=8, using only +/- constant shifts fails at the requested endpoint.
    F = cube(8,1)
    diff = rows(8,disc(F+z)-disc(F-z),3)
    assert min(diff) == 12 and diff[12] == Q(1,6350400)
    # delta=M*z. A log-coordinate correction of delta^2/M moves the
    # polynomial by (8)_4/4 times the degree-four cubic Appell polynomial.
    M = 4191264000
    centre = F + 420*M*z**2*cube(4,1)
    W = disc(centre+M*z)-disc(centre-M*z)
    assert min(s for _,m,s in W.to_dict() if 28-m<=12) == 5
    assert rows(8,W,1)[13] == 2*M*132
    print("n=8 corrected prefix through 12: first difference order 5; at 13: order 1 PASS")
    print("Controls: scale, sign, reflection, last coefficient and paired inputs PASS")
    print("n=8 naive opposite shifts: [z^3] difference at c_12 =", diff[12])


if __name__ == "__main__":
    H = [heat(i) for i in range(13)]
    rng = Random(24122026)
    print("Exact multivariate discriminants: python-flint",flint.__version__)
    for a, shift, top in [(1,0,12),(-2,1,10),(3,-3,9)]:
        totals = [test_cubic(n,a,shift) for n in range(2,top+1)]
        print(f"a={a}, shift={shift}, n=2..{top}:",
              sum(t[0] for t in totals),"first pivots;",
              sum(t[1] for t in totals),"mixed pivots PASS",flush=True)
    count = sum(test_general(n,rng) for n in range(3,11) for _ in range(3))
    print("General signed log diagonals and triangular quadratics:", count,"PASS")
    controls()
    print("PASS")
