"""Plant inputs with a symbolic cubic parameter, then evaluate the raw record."""
from fractions import Fraction as Q
from math import comb
from exact import disc, heat, lc, cube, x, u, z
import exact
from inverse import recover

if not __debug__:
    raise SystemExit("Run without -O.")
exact.H = [heat(i) for i in range(13)]
cases = bad = 0
for n in range(3,13):
    M = comb(n,2)
    F = cube(n,z)
    d = {tuple(map(int,key)):value for key,value in disc(F).to_dict().items()}
    assert all(i==0 and k%2==0 for i,_,k in d)
    for tau,a2 in ((0,1),(1,2),(-2,-1),(Q(3,5),Q(-7,11)),(Q(-1,3),0)):
        # Expand D(u+tau) directly in the two indeterminates u and a.
        c = [Q(0)]*(n+1)
        for (_,m,k),value in d.items():
            for i in range(M-m,n+1):
                c[i] += (Q(int(value),lc(n))*a2**(k//2)
                         *comb(m,M-i)*tau**(m-M+i))
        s = [Q(0)]
        for j in range(1,n+1):
            s.append(-j*c[j]-sum(c[i]*s[j-i] for i in range(1,j)))
        # Read off the planted source at u=tau using the factorial expansion.
        P = [[Q(0),Q(0)] for _ in range(n+1)]
        for key,value in F.to_dict().items():
            i,m,k = map(int,key)
            P[n-i][k%2] += int(value)*tau**m*a2**(k//2)
        for values,moments in ((s,True),(c,False)):
            v = [values[1]]+values[3:]
            T,A,B = recover(n,v,moments=moments)
            assert (T,A,B)==(tau,a2,list(map(tuple,P)))
            cases += 1
            if n>3:
                v[-1] += Q(1,17)
                try:
                    recover(n,v,moments=moments)
                except ValueError as err:
                    assert str(err).endswith(f"at c_{n}.")
                    bad += 1
                else:
                    raise AssertionError("Accepted a planted change.")
print("Exact recoveries from sparse moments or coefficients:",cases,"PASS")
print("Last-coordinate corruptions rejected at the correct index:",bad,"PASS")
print("Includes zero, negative, nonsquare and fractional parameters; n=3..12.")
print("PASS")
