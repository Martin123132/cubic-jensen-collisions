"""Arithmetic and negative controls for Sections 10--14; no analytic oracle."""
from fractions import Fraction as Q
from math import isqrt, lcm, prod
from pencil import matrix, comb, monotonic


def isprime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))


def analytic_constants():
    # Upper bounds expressed rationally. log 2 < .7, e > 2.718.
    e = sum(Q(1,i) for i in [1,1,2,6,24,120,720,5040])
    assert e > Q(2718,1000)
    assert 2**10 < e**7 and 41*6**6 < e**15
    ps = [p for p in range(2,41) if isprime(p)]
    assert Q(7,10)*sum(Q((p-1).bit_length(),p-1) for p in ps) < 4
    assert 40 < e**4 and Q(2*5,40) < Q(1,3)
    assert 18 + 12 + 1 + 12 == 43 < Q(132,3)
    # x=8000 is the least log tested in the supplementary sieve.
    w = 5000
    assert Q(w,1)/(Q(98,100)*w-1)+Q(w*(1+2450)**2,2**100) < Q(103,100)
    x = 8000
    l = Q(72,100)*x-1
    assert l > w and Q(103,100)*(1+(Q(14,100)*x+1)/l) < Q(126,100)
    assert Q(16,100)*Q(14,100)*x-6 == Q(866,5) > 4*43
    assert Q(1,3)-Q(1,3*41) > Q(1,4)
    assert Q(1600-4,3) > 528 and 44 < e**4
    print('rational constant bounds passed; supplementary weight 866/5 > 172')


def rows():
    count = equal = 0
    for p in [41,43,53,101,337]:
        for k in [1,2,3,5,8,p-1,p,p+1,p*p,p**8]:
            f, d = 0,k
            while d:
                d //= p
                f += d
            for h in range(p):
                n = k*p+h
                fp = sum(n//p**i for i in range(1,12))
                assert fp==k+f
                # Evaluate 12p times (12) using the worst costs of each case.
                for j3,v12,credit in [
                    (2*k+3*f+2,0,4),             # at most one small
                    (3*k+6*f+3,6,4),             # unit heat, both small
                    (4*k+6*f+4,12,0),            # outside useful set
                    (4*k+6*f+4,16,4),            # type 01
                    (4*k+6*f+4,Q(16*p-4,p),3)]:  # type 12
                    gap = 12*p*(3*fp-j3)+n*v12-(-12*p*(3*f+4)+credit*n)
                    assert gap >= 0
                    equal += int(gap==0)
                    count += 1
    print('cost-envelope checks, equalities (including formal endpoints)',count,equal)


def sieve(z):
    def mob(n):
        s = 1
        for p in ps:
            if n%p == 0:
                if n%(p*p)==0:
                    return 0
                s *= -1
        return s
    ps = [p for p in range(2,z+1) if isprime(p)]
    ds = [d for d in range(1,z+1) if d%3 and mob(d)]
    phi = {d:prod(p-1 for p in ps if d%p==0) for d in ds}
    g = sum(Q(1,phi[d]) for d in ds)
    assert g >= sum(Q(1,d) for d in range(1,z+1) if d%3)
    y = {l:mob(l)/(phi[l]*g) for l in ds}
    lam = {d:d*sum(mob(m//d)*y[m] for m in ds if m%d==0) for d in ds}
    assert lam[1] == 1 and all(abs(lam[d]) <= Q(d,phi[d]) for d in ds)
    assert sum(lam[d]*lam[t]/lcm(d,t) for d in ds for t in ds)==1/g
    for start in [z,z*z+5]:
        for b in (1,2):
            L = 53*z
            ints = [m for m in range(start+1,start+L+1) if m%3==b]
            actual = sum(sum(lam[d] for d in ds if m%d==0)**2 for m in ints)
            assert sum(isprime(m) for m in ints) <= actual
            assert abs(actual-L/(3*g)) <= sum(map(abs,lam.values()))**2
    return len(ds)


def classes():
    for n,(k,p) in enumerate([(1,2),(1,1),(2,1)]):
        def types(k,p):
            return {(n-k*p)%3,(n-(k-1)*p)%3}
        assert types(k,p) == {0,1}
        for r in (1,2):
            assert sum(types(j,r)=={0,2} for j in range(3)) == 1
    print('all window classes passed; Selberg supports at 8,32,80:',
          [sieve(z) for z in (8,32,80)])


def reduced_discs():
    # D is multiplied by its constant leading factor; include it in the height.
    for k in range(2,19):
        d = comb(k,2)
        D = matrix(k,0,1).charpoly()
        a = prod(i**i for i in range(1,k+1))
        disc = abs(int(D.resultant(D.derivative())))*a**(2*d-2)
        assert disc and (k < 5 or disc < k**(2*k**4))
    print('nonzero heat discriminant-of-discriminant checks: degrees 2..18')


if __name__ == '__main__':
    limit = monotonic()+60
    for test in [analytic_constants, rows, classes, reduced_discs]:
        assert monotonic() < limit
        test()
