"""Exact controls for the equivalence and non-implication arguments. No proof data loaded."""
from sympy import (Rational as Q, Poly, discriminant, expand,
                   factorial, simplify, symbols, zeros)

x, q, t, g, c, h = symbols("x q t g c h")
d, l, m, r, n = symbols("d l m r n")


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def coeff(k, u2, u3):
    # k! [z^k] exp(x z + u2 z^2 + u3 z^3)
    return expand(sum(factorial(k)*x**(k-2*i-3*j)*u2**i*u3**j /
                      (factorial(i)*factorial(j)*factorial(k-2*i-3*j))
                      for j in range(k//3+1) for i in range((k-3*j)//2+1)))


def translations():
    for k in range(3, 11):
        p = coeff(k,q,Q(1,12))
        A = coeff(k,-Q(1,2),-g/3)
        J = zeros(k)
        for j in range(k):
            if j+1 < k:
                J[j,j+1] = 1
            if j >= 1:
                J[j,j-1] = j
            if j >= 2:
                J[j,j-2] = g*j*(j-1)
        need(expand(J.charpoly(x).as_expr() - A)==0, (k,"pencil"))
        # g=-1/(4*l^3), t=h^2, h>0
        need(expand(p.subs({q:-l**2/2,x:l*x})/l**k -
                    A.subs(g,-1/(4*l**3)))==0,(k,"skew"))
        need(expand(coeff(k,-h**2/2,-h**2/3).subs(x,h*x)/h**k -
                    A.subs(g,1/h))==0,(k,"time"))
        disc = Poly(discriminant(p.subs(q,-3*c/8),x),c)
        need(disc.degree()==k*(k-1)//2 and
             all((j[0]-disc.degree())%3==0 for j in disc.monoms()),(k,"cubic orbits"))
    print("n=3..10: pencil, skew, time and discriminant orbit identities passed")
    need(simplify((n-m/(m-l))-((n-1)-l/(m-l)))==0,"shift")
    need(simplify((n-m/(r-m))-((n-1)-l/(m-l))-m*(1/(m-l)-1/(r-m)))==0,"difference")
    need(simplify((n-1-d)*m-(n-d)*l-((n-1)-l/(m-l)-d)*(m-l))==0,"comparison")
    print("three symbolic shift identities passed")


def counterexample():
    f = expand((x-5)**2*(x-4)*x*(x+14))
    q5 = -Q(131,20)
    p5 = expand(f+t*f.diff(x,2)+t**2*f.diff(x,4)/2)
    p4 = expand(p5.diff(x)/5)
    p3 = expand(p4.diff(x)/4)
    for p in (p3,p4,p5):
        need(expand(p.diff(t)-p.diff(x,2))==0,"heat")
    need(expand(p3-(x**3+6*(q5+t)*x+81))==0,"cubic generator")
    # Match the logarithm through degree 5, before a single common rescaling.
    b4 = (-1400-60*q5**2)/120
    b5 = -Q(27,2)*q5
    need(expand(coeff(5,q5+t,Q(27,2))+120*(b4*x+b5)-p5)==0,"log match")
    need(Q(27,2)/162==Q(1,12),"spatial scaling")
    need(p4.subs({x:0,t:0})<0 and p4.subs({x:0,t:Q(1,4)})<0,"zero barrier")
    need(p4.subs({x:2,t:Q(1,4)})>0 and p4.diff(t).subs({x:2,t:Q(1,4)})<0,"two barrier")
    need(p4.diff(t,2)==24,"convex barriers")
    disc4 = discriminant(p4.subs(t,Q(1,4)),x)
    need(disc4<0,"quartic loss")
    cube3 = Q(81**2,32)
    need(expand(discriminant(p3,x)+864*((q5+t)**3+cube3))==0,"cubic contact")
    need(cube3 < Q(63,10)**3,"time ordering")
    upper = (-q5)**3-2*Q(63,10)**3+cube3
    need(upper == -Q(112411,8000),"negative curvature")
    print("Appell perturbation: b4 =",b4,"b5 =",b5,"before rescaling")
    print("p4(0,t) =",p4.subs(x,0),"; p4(2,t) =",p4.subs(x,2))
    print("quartic discriminant after 1/4 =",disc4)
    print("second difference of (-q)^3 strictly below",upper)
    print("after matching cubic coefficient, strictly below",upper*Q(8,3)**3/162**2)


if __name__ == '__main__':
    translations()
    counterexample()
    print("PASS")
