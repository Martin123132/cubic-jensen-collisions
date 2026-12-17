"""Arb witnesses for a non-polynomial heat solution, independent of the recurrence."""
import json
from math import factorial
import sys
if len(sys.argv) == 2:
    sys.path.insert(0,sys.argv[1])
import flint
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Do not disable assertions.")
ctx.prec = 480
M = 128
# Uniform enclosure for derivatives of orders 0, 1, 2 on |z| <= 4.
# For k>=129, majorant k^2 36^k/(2k)! has successive ratio below 1/2.
k = M+1
assert 2*36*(k+1)**2 < k*k*(2*k+1)*(2*k+2)
assert 2*k*k*36**k*2**650 < factorial(2*k)
tail = arb(0,(1,-650))
rho = -arb.pi()**2/4
Y = 1/arb(4).root(3)
Q = -Y**2/2


def coefficients(D,harmonic):
    a = [arb(1)]
    for j in range(M):
        a.append(a[-1]*(D-j)*harmonic**2 / (D*(2*j+1)*(2*j+2)))
    return a


def jets(a,z):
    assert abs(z)<4
    s,first,second = a[-1],arb(0),arb(0)
    for c in a[-2::-1]:
        s,first,second = s*z+c, first*z+s,second*z+2*first
    return s+tail,first+tail,second+tail


def contact(N):
    D = N**3
    A,B = coefficients(D,1),coefficients(D,3)
    def values(z):
        a,ap,app = jets(A,z)
        b,bp,bpp = jets(B,z)
        return ap*b-a*bp,app*b-a*bpp,a,b
    # Newton supplies a proposed midpoint only. Proof uses endpoint signs,
    # derivative on the entire interval, and the actual two harmonic factors.
    x = (rho*(1+Y/N**2)).mid()
    for _ in range(10):
        W,V,_,_ = values(x)
        x = (x-W/V).mid()
    rad = arb(2)**(-240)
    left = values(x-rad)[0]
    right = values(x+rad)[0]
    box = x+arb(0,(1,-240))
    W,V,a,b = values(box)
    assert left*right<0 and W.contains(0) and not V.contains(0)
    assert a*b<0 and V/(8*a*b)>0
    t = (-3*a/b).log()/8
    q = 4*N**4*(t-rho/(8*D))/rho
    y = (box/rho-1)*N**2
    n1 = N*(q-Q)
    n2 = N*(y-Y)
    assert abs(q-Q)<arb(1)/N and abs(y-Y)<arb(1)/N
    assert abs(n1-Y/2)<arb(1)/N and abs(n2-arb(1)/4)<arb(2)/N
    assert t<0 and t>rho/(8*D)
    return dict(N=N,D=D,z=box.str(90),t=t.str(42),q=q.str(36),y=y.str(36),
                shift_q=n1.str(24),shift_y=n2.str(24),
                W_left=left.str(12),W_right=right.str(12),
                W_prime=V.str(12),time_curvature=(V/(8*a*b)).str(12))


rows = [contact(N) for N in (16,64,256,1024,4096)]
print(json.dumps(dict(flint=flint.__version__,precision_bits=ctx.prec,terms=M+1,
             limit_q=Q.str(32),limit_y=Y.str(32),certificates=rows),indent=2))
