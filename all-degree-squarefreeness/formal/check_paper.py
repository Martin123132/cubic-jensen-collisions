"""Short independent controls for paper eight. Standard library only."""
from fractions import Fraction as Q
from math import factorial as fac, isqrt

N = 10726905041


def check(test):
    if not test:
        raise ArithmeticError("control failed")


def log_bounds(x):
    # Range reduction to [1,2]; bound the positive atanh tail geometrically.
    def small(y):
        z = (y-1)/(y+1)
        check(0 <= z <= Q(1,3))
        a = sum(2*z**(2*i+1)/(2*i+1) for i in range(20))
        return a, a + 2*z**41/(41*(1-z*z))
    x = Q(x)
    m = 0
    while x > 2:
        x /= 2
        m += 1
    return tuple(a+m*b for a,b in zip(small(x), small(Q(2))))


def budget():
    def hi(x):
        return log_bounds(x)[1]
    upper = Q(10,9) + Q(4,3)*hi(Q(9,2)) + 2*hi(Q(13,4))
    check(upper < Q("5.49"))
    check(log_bounds(N)[0] > Q("23.08"))
    check(hi(2)+hi(3)/2 < Q("1.243"))
    check(hi(5)/20+(hi(5)+Q(7,5))/10 < Q("0.3861"))
    check(Q(4,3)*Q("1.12")/2 < Q("0.75"))
    q = 100000
    check(q*q < N)
    check(2*hi(Q(9,2))+Q(8,3)*hi(q+1) < Q(q,1000))
    check(hi(2*(q+1)**2+1) < Q(q,1000))
    check(Q(8,3)*Q(q+1,q)*(1+hi(q)) < Q(q,1000))
    lower = Q(7,18)*Q("23.08") - Q(8,9) - sum(map(Q,("0.18","1.243","0.3861","0.75","0.003")))
    check(lower == Q(165737,30000) and lower > Q("5.52"))
    bits = ''.join(str(i-i//2-i//3-i//5+i//30) for i in range(30))
    check(bits == '011111011101011001010001000001')
    print("Budget: upper < 5.49, lower >=", lower, "; 30 floor residues OK")


def coefficients(n):
    for l in range(n//3+1):
        for j in range((n-3*l)//2+1):
            i = n-3*l-2*j
            c, rem = divmod(fac(n),fac(i)*2**j*fac(j)*3**l*fac(l))
            check(rem == 0)
            yield i,j,c


def origin(n, p):
    a = [0]*(n//2+1)
    for i,j,c in coefficients(n):
        if not i:
            check(c % p == 0)
            a[j] = (c//p) % p
    while a and not a[-1]:
        a.pop()
    return a


def monic_gcd(a,b,p):
    while b:
        while len(a) >= len(b):
            c = a[-1]*pow(b[-1],-1,p) % p
            for i,x in enumerate(reversed(b),1):
                a[-i] = (a[-i]-c*x) % p
            while a and not a[-1]:
                a.pop()
        a,b = b,a
    return [(x*pow(a[-1],-1,p))%p for x in a]


def rescue():
    for p,expected in [(109,[0,1]),(67,[0,33,0,0,1])]:
        g,h,j = [origin(n,p) for n in (125,124,123)]
        check(monic_gcd(g,h,p) == expected)
    for n in (124,125):
        # At z^3 = 34, z^n C_n(0,z) is an ordinary integer.
        value = sum(c*34**((n+j)//3) for i,j,c in coefficients(n) if i == 0)
        check(value % 67**2 == 0)
    check(all(pow(x,3,67)!=34 for x in range(67)))
    for n in (11,12):
        check(sum(c*79**i for i,j,c in coefficients(n) if j == 0)%113 == 0)
    print("125: divided-row gcd u at 109 and u(u^3+33) at 67; 113 and 67 obstructions OK")


def windows():
    for d,chain in [(281,[(100000,42),(4096,15),(512,6),(40,2)]),
                    (381,[(145000,22),(4096,9),(74,2)])]:
        check(720752-d > 12*d+1)
        for cut,next_d in chain:
            check(cut >= max(40,d*(d-1)+2) and next_d < d)
            d = next_d
        check(d == 2)
    check(103601**2 > N-1)
    p = N-1-381
    check(p == 10726904659)
    def prime(n):
        return n>1 and all(n % j for j in range(2,isqrt(n)+1))
    check(prime(p) and not any(map(prime,range(p+1,N))))
    check(720752+4*200000000+199279249 == 1000000001)
    check(1000000001+48*200000000+126905040 == N)
    print("Both chains, unequal job lengths and sharp final prime distance 381 OK")


if __name__ == "__main__":
    budget()
    rescue()
    windows()
