"""A second route to the two pivot arrays, over finite fields.

Evaluate at critical points, not the zeros used in the proof. Work modulo
F' by Euclidean inversion; no multivariate discriminant calls. The DFT
recovers all relevant leading coefficients, with no aliasing.
"""
from math import comb, prod
from flint import ctx, nmod_poly, nmod_mat

if not __debug__:
    raise SystemExit("Run without -O.")
ctx.threads = 1


def run(n, p, primitive, a, shift):
    N = n*(n-1)//2
    m = 1 << N.bit_length()
    assert (p-1) % m == 0 and p > n
    w = pow(primitive,(p-1)//m,p)
    assert pow(w,m,p) == 1 and pow(w,m//2,p) != 1
    lead = (-1)**N * prod(pow(k,k,p) for k in range(1,n+1)) % p
    x = nmod_poly([0,1],p)
    one = nmod_poly([1],p)

    def evaluate(u):
        v = (u+shift) % p
        A, H = [one,x], [one,x]
        for i in range(1,n):
            A.append(x*A[i]+(i*v%p)*A[i-1]+(i*(i-1)*a%p)*A[i-2])
            H.append(x*H[i]+(i*v%p)*H[i-1])
        f, g = A[n], A[n-1]
        assert f.derivative() == n*g
        d, inv, _ = f.xgcd(g)
        if d != one or not g.gcd(g.derivative()).is_one():
            return None
        # disc(F)=(-1)^N n^n prod_{g(b)=0} F(b), g=F'/n monic.
        D = (-1)**N * pow(n,n,p)*int(g.resultant(f))*pow(lead,-1,p) % p
        assert D
        # Tr(T/F) = coefficient of X^(n-2) in T*g'/F mod g.
        weight = (g.derivative()*inv) % g
        def tr(poly, W):
            return int(((poly*W) % g)[n-2])

        s = int(weight[n-2])
        mixed = (s*weight - weight*inv) % g
        vals = [D*tr(H[n-j],weight) % p for j in range(2,n+1)]
        # Differentiating in the constant keeps all critical points fixed.
        for i in range(4,n+1):
            scale = prod(range(n-i+1,n+1))//i
            vals.append(D*scale*tr(A[n-i],mixed) % p)
        return [D]+vals

    for base in (1,7,5,11,17,19):
        nodes = [base*pow(w,i,p)%p for i in range(m)]
        values = []
        for t in nodes:
            ev = evaluate(t)
            if ev is None:
                break
            values.append(ev)
        if len(values) == m:
            break
    assert len(values) == m
    # Sum D(t) t^(r-N)/m extracts coefficient [u^(N-r)].
    inv_m = pow(m,-1,p)
    weights = [pow(t,-N,p)*inv_m % p for t in nodes]
    left = []
    for _ in range(min(2*n-3,N)+1):
        left.append(weights)
        weights = [(v*t)%p for v,t in zip(weights,nodes)]
    out = nmod_mat(left,p)*nmod_mat(values,p)
    assert int(out[0,0]) == 1 and int(out[1,0]) == N*shift % p
    zeros = 0
    def check(col, pos, expected):
        nonlocal zeros
        assert expected % p
        assert int(out[pos,col]) == expected % p, (n,col,pos,out[pos,col])
        for r in range(pos):
            assert not int(out[r,col]), (n,col,r)
        zeros += pos
    for j in range(2,n+1):
        check(j-1, 2*j-3, comb(2*j-4,j-2)//(j-1)*pow(a,j-2,p))
    for i in range(4,n+1):
        check(n+i-4, 2*n-i, (-1)**(i-1)*comb(2*n-i-1,n-i)*pow(a,n-i,p))
    print(f"p={p}, n={n}, a={a}, shift={shift}: {m} nodes, "
          f"{2*n-4} pivots, {zeros} preceding zeros PASS",flush=True)
    return m,2*n-4,zeros


if __name__ == "__main__":
    suites = [(n,998244353,3,1,0) for n in (4,8,13,17,24,32,47,64)]
    suites += [(n,1004535809,3,-3,7) for n in (11,18,29,43)]
    rows = [run(*args) for args in suites]
    print("Totals (nodes, pivots, zeros):", *(sum(col) for col in zip(*rows)))
    # A field of small characteristic can kill a pivot despite p > n.
    assert comb(18,9)//10 % 17 == 0
    print("Small-characteristic control: Cat_9 = 4862 vanishes modulo 17; n=11.")
    print("PASS")
