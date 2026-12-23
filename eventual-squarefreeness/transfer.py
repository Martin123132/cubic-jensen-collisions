"""Test the quotient contact reduction, precision threshold, and its two failure modes."""
from pencil import matrix, nmod_mat, comb, monotonic
from flint import fmpz_mod_poly_ctx, nmod_poly
from local import val


def safe(k,p):
    d = comb(k,2)
    D = nmod_mat(d,d,matrix(k,0,1).entries(),p).charpoly()
    return D.gcd(D.derivative()).degree() == 0


def recurrence(x,u,k,reduce):
    a,b,c = 0*x, x**0, x
    for i in range(1,k):
        a,b,c = b,c,reduce(x*c + i*u*b + i*(i-1)*a)
    return c,k*b


def trial(p,k,y,v):
    # z^(6p)=p. Locations a,b have normalized p-th powers equal mod z,
    # but for l=5 they are unequal mod pi=z^(2p). The root y is rational mod p.
    h = 0 if p%3 == 1 else 1
    n = k*p+h
    assert sorted([h%3,(h+p)%3]) == [0,1]
    prec = k+5
    R = fmpz_mod_poly_ctx(p**prec)
    z = R.gen()
    q = z**(6*p)-p
    def mod(f):
        return f % q
    def cost(f):
        return min([6*p*prec]+[i+6*p*val(int(w),p)
                  for i,w in enumerate(mod(f).coeffs()) if int(w)])
    u = -v*z**2
    V = R([v**p])
    for l in (0,5,6):
        x = y*z**4 + (z**l if l else R([0]))
        # Divide by z^(4p) before reducing, since the initial factor is exact.
        Y = pow(y+(z**(l-4) if l else R([0])),p,q)
        f,g = recurrence(Y,V,k,mod)
        assert cost(f) >= 2*p
        assert (cost(g) >= 2*p) == (l!=5)
        if l:
            assert cost(Y-y**p) == p*(l-4)
        hi,sl = recurrence(x,u,n,mod)
        # U0 and U1 are the two normalized first columns, before division.
        U0,_ = recurrence(x,u,k*p,mod)
        W,_ = recurrence(x,u,(k-1)*p,mod)
        U1 = k*p*W
        for i,(A,C) in enumerate([(U0,f),(U1,g)]):
            off = (2*k+i)*2*p
            assert cost(A-pow(z,off,q)*C) >= off+2*p
        if l == 5:
            assert cost(U1) == (4*k+3)*p
            assert min(cost(hi),cost(sl)) < (4*k+4)*p
        else:
            assert cost(U1) >= (4*k+4)*p
    # No assertion that the controls at l=6 are exact high contacts.


if __name__ == '__main__':
    limit = monotonic()+90
    passed = excluded = rational = trials = 0
    for p in (41,43,47,53,59,61,67,71):
        X = nmod_poly([0,1],p)
        for k in range(2,15):
            assert monotonic() < limit
            if not safe(k,p):
                excluded += 1
                continue
            passed += 1
            seen = False
            for v in range(p):
                f,g = recurrence(X,v,k,lambda f:f)
                G = f.gcd(g)
                assert G.degree() <= 1
                if G.degree() == 1:
                    y = (-int(G[0])) % p
                    assert f.derivative().derivative()(y) != 0
                    rational += 1
                    if y and v and not seen and k<=8:
                        trial(p,k,y,v)
                        trials += 1
                        seen = True
    assert trials and excluded
    print('low discriminants: safe reduction, rejected, rational contacts',passed,excluded,rational)
    print('ramified triples of tests, raw column comparisons',trials,trials*6)
    print('value passes but derivative rejects below precision:',trials)
    assert not safe(5,53)
    X = nmod_poly([0,1],53)
    f,g = recurrence(X,34,5,lambda f:f)
    assert f.gcd(g).degree() == 2
    print('unsafe reduction control: degree 5 heat 34 at 53 has two contacts')
