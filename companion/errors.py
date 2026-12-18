"""Use Arb to evaluate the uniform bounds in Sections 8 and 9 of convexity.tex."""
from flint import arb as R, ctx


def integral(j, d):
    a = R(j+1)/4
    return R(d)**a * a.gamma()/4


def tangent(start, power, d, linear, quadratic=0):
    # Integral of r^power * exp(-r^4/d+linear*r+quadratic*r^2).
    r = R(start)
    rate = 4*r**3/d-linear-2*quadratic*r-power/r
    if not (rate > 0 and 12*r*r/d > 2*quadratic):
        raise ArithmeticError("tangent")
    return r**power * (-r**4/d+linear*r+quadratic*r**2).exp()/rate


def check_errors(J=80,K=144):
    if (J,K) != (80,144):
        raise ValueError("new truncation requires fresh proof")
    ctx.prec = 160
    m = sum(integral(j,32) for j in range(3))*R(106).exp()/2**1400
    if not (m < R(1)/2**1000):
        raise ArithmeticError("moment seed")
    print("seed tail (included in ball arithmetic)",m.str(10))
    r6,r8 = R(6),R(8)
    c = R(7)/4
    jtail = (16*64*R(6).exp()*(5*J**2+40*J+180)*(R(2)/15)**J
             *(integral(J,40)+integral(J+4,40)))
    extend = 16*64*181*tangent(6,J+4,32,c)/r6**J
    ray = 16*(tangent(6,14,24,c)+tangent(8,14,48,c))
    arc_end = 10**10*r8**22*(-r8**4/12+R(245)/100*r8).exp()
    v,z = R(53)/20,R(2)/5
    low = 8*(1+r8**4)*(1+(2*r8/15)**J)*(8*v+64*z).exp()
    high = 4*(R(2)/15)**J*tangent(8,J+4,32,v,z)
    ktail = 16*64*J**3*(low+high)/2**K
    errs = jtail, extend, ray, arc_end, ktail
    for name,val in zip(("j>=80","extend","real ray","arc + endpoint","k>=144","total"),(*errs,sum(errs))):
        print(name,val.str(12))
    if not (sum(errs) < R(1)/10000):
        raise ArithmeticError("insufficient uniform error budget")


if __name__ == '__main__':
    check_errors()
