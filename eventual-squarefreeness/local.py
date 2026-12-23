"""Integral recurrence tests. No connected-component formula used to produce C."""
from pencil import factorial, comb, monotonic
from flint import fmpz_mod_poly_ctx


def val(x, p):
    if not x:
        return 10**9
    if x % p:
        return 0
    if x.bit_length() > 256:
        lo, hi = 1, x.bit_length()
        while hi-lo > 1:
            mid = (lo+hi)//2
            if x % p**mid:
                hi = mid
            else:
                lo = mid
        return lo
    d = 0
    while x % p == 0:
        x //= p
        d += 1
    return d


def jets(seq, d):
    return (seq[d], d*seq[d-1] if d else 0, d*(d-1)*seq[d-2] if d > 1 else 0)


def det(s):
    (a,b,c), (d,e,f), (g,h,i) = s
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)


def small(p):
    c = [1, 0]
    for j in range(1, 3*p-1):
        c.append(j*(j-1)*c[j-2])
    for h in range(p):
        rows = [jets(c, h + p*i) for i in range(3)]
        for i, r in enumerate(rows):
            for l, x in enumerate(r):
                assert (val(x, p) == i) == ((h + p*i) % 3 == l)
        assert val(det(rows), p) == 3
    ranks = 0
    for u in range(p):
        a = [1, 0]
        for j in range(1, 2*p-1):
            a.append((j*u*a[j-1]+j*(j-1)*a[j-2]) % (p*p))
        for h in range(p):
            r, s = jets(a, h), jets(a, p+h)
            assert min(val(r[l]*s[m]-r[m]*s[l], p)
                       for m in range(3) for l in range(m)) == 1
            ranks += 1
    return ranks


def ramified(p, a, b):
    # pi=z^p, z^(3p)=p. The caller uses a,b rational integers.
    top = 10
    prec = 12
    R = fmpz_mod_poly_ctx(p**prec)
    z = R.gen()
    q = z**(3*p)-p
    x, u = a*z**2, b*z
    def cost(f):
        return min([3*p*prec]+[i+3*p*val(int(w),p)
                                 for i,w in enumerate((f % q).coeffs()) if int(w)])
    row = [R([1]), x]
    for j in range(1, top*p):
        row.append((x*row[j]+j*u*row[j-1]+j*(j-1)*row[j-2]) % q)
    lo = [1, a**p]
    for j in range(1, top):
        lo.append(lo[1]*lo[j]-j*b**p*lo[j-1]+j*(j-1)*lo[j-2])
    count = exact = 0
    for k in range(2, top+1):
        for i in range(3):
            src = comb(k,i)*factorial(i)*p**i*row[(k-i)*p]
            ref = jets(lo,k)[i]*pow(z,(2*k+i)*p,q)
            w = cost(src-ref)
            assert w >= (2*k+i+1)*p
            exact += int(w == (2*k+i+1)*p)
            count += 1
    cases = [0,0,0]
    for h in range(p):
        F,Fx,_ = jets(row,h)
        G,Gx,_ = jets(row,p+h)
        d = cost(F*Gx-Fx*G)-3*p
        key = sorted([h % 3, (p+h) % 3])
        if key == [0,1]:
            assert d == 0
        if key == [1,2]:
            assert d == 1
        if key == [0,2]:
            assert d >= 2
        cases[sum(key)-1] += 1
    return count, exact, cases


def high(p, k, x, u, r):
    # v of the entire jet, not just its second derivative at a noncontact.
    vfac = val(factorial(k), p)
    bound = (r-1)*(k+1) + r*vfac
    mod = p**(bound//r+3)
    c = [1,x]
    for j in range(1, (k+1)*p-1):
        c.append((x*c[j]+j*u*c[j-1]+j*(j-1)*c[j-2]) % mod)
    # Compute factorial costs independently from the coefficient recursion.
    av = []
    vf = 0
    for i in range(k+1):
        av.append(val(c[(k-i)*p],p)+i+vf)
        if i < k:
            vf += val(k-i,p)
    first = min(range(k+1),key=lambda i: r*av[i]-i)
    assert first < r
    for h in range(p):
        w = min(val(x,p) for x in jets(c,k*p+h))
        assert w == min(av[:r])
        assert r*w <= bound
    return first, bound-r*min(av[:r])


if __name__ == '__main__':
    limit = monotonic() + 90
    for p in [41,43,47,53,59,61,67,71]:
        assert monotonic() < limit
        print('p, rank-3, rank-2',p,p,small(p))
    edges = rows = 0
    types = [0,0,0]
    for p in [41,43,47,53]:
        for a,b in [(1,1),(-1,2),(p-3,1),(1,-1),(2,4)]:
            assert monotonic() < limit
            count, exact, cases = ramified(p,a,b)
            edges += exact
            rows += count
            types = [x+y for x,y in zip(types,cases)]
    print('fractional-scale comparisons, exactly at allowance, W types 01/02/12',rows,edges,types)
    tests = tight = 0
    for p in [41,43]:
        for r in [2,3]:
            hits = set()
            for k in [1,2,3,5,6,9,10,11,p-1,p,p+1,2*p,p*p,p*p+1]:
                assert monotonic() < limit
                i, extra = high(p,k,p,1 if r==2 else p,r)
                tests += p
                tight += p*int(extra==0)
                hits.add(i)
            print('p, r, first minimizers',p,r,sorted(hits))
    print('high full-jet rows, exact upper edge', tests,tight)
