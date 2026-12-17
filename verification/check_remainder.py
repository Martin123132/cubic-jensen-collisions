"""Test an input of positive exponential type via its exact finite Jensen image."""
import json
import sys
from pathlib import Path

if len(sys.argv) == 2:
    sys.path.insert(0, sys.argv[1])
from flint import arb, arb_series, ctx

if not __debug__:
    raise RuntimeError("Use normal Python; assertions are part of the checks.")


def trial(bits, N):
    ctx.prec = bits
    ctx.cap = 4
    # F(0,z)=(z+1)^3 exp(z+1), b=2, rho=-1, y=1, q=0. Extract
    # d^3/dlambda^3 of the finite Jensen image at lambda=1.
    lam = arb_series([1, 1])
    D = N**3
    d = arb(1)/N
    t = -arb(1)/(8*D)
    z = -1-d*d
    den = 1-4*t*lam
    image = lam.exp() / den.sqrt() * (1+z*lam/(D*den))**D
    G = 6*image[3]/(-d*d)**3
    E = (G-arb(3)/2+9*d/4)/(d*d)
    assert E.is_finite() and E.rad() < arb(2)**(-100)
    assert abs(E+arb(27)/16) < 8*d
    assert E < -1 and E > -2
    return E


def main():
    rows = []
    for N in (16,32,64,128,256,512,1024):
        value = trial(256,N)
        high = trial(384,N)
        assert high.overlaps(value)
        rows.append({"N":N,"D":N**3,"E":high.str(22)})
    print(json.dumps(rows,indent=2))


if __name__ == "__main__":
    main()
