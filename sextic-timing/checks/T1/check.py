"""Exact controls for T1. No external data. Run with Python and SymPy."""
from itertools import product
from math import prod
import sympy as s

x, y, a, b, c, d, t, L, M = s.symbols("x y a b c d t L M")
norm = -prod(j**j for j in range(1, 7))


def require(flag, name):
    if not flag:
        raise ArithmeticError(name)


def zero(expr, name):
    require(s.expand(expr) == 0, name)


def heat(f):
    return sum(s.diff(f, x, 2*i)*t**i/(2**i*s.factorial(i)) for i in range(4))


def record(f):
    return s.expand(s.discriminant(f, x)/norm)


def pure():
    # Extract the actual heat discriminant, without any row formulas.
    F = heat(x**6 + 90*b*x**2 + 144*c*x)
    R = record(F)
    q = L**3 + 72*L**2 + 432*L - 6912
    zero(R.subs(b, 0) - (t**15 + 72*c**2*t**10 + 432*c**4*t**5 - 6912*c**6), 'pure record')
    zero(R.diff(b).subs(b, 0) - 12960*t**3*c**4, 'rank repair')
    require(s.discriminant(q, L) == 2**15*3**11 and q.subs(L, 0) != 0, 'simple record')
    P = F.subs({t:-100, b:0, c:1})
    signs = tuple(s.sign(P.subs(x, z)) for z in (-40, -20, -10, 0, 10, 20, 40))
    require(signs == (1,-1,1,-1,1,-1,1), 'real-root barriers')
    print('Pure fifth coordinate: derivative 12960*c^4*t^3; squarefree record and seven signs PASS')


U = t**2 - 3*b
V = t**3 - 9*b*t + 3*d
A = t**3 + 6*b*t + 8*d
B = 5*U**3 - 2*V**2
G = (y+5*t)**3 - 30*U*(y+5*t) + 40*V


def even():
    F = heat(x**6 + 40*a*x**3 + 90*b*x**2 + 144*c*x + 40*a**2 + 120*d)
    zero(F.subs({a:0, c:0}) - G.subs(y, x**2), 'even slice')
    zero(G.subs(y, 0) - 15*A, 'origin')
    zero(s.discriminant(G, y) - 21600*B, 'inner discriminant')
    zero(record(F.subs({a:0, c:0})) - A*B**2/9, 'outer record')
    zero(B.diff(t) + 6*U**2*y - 6*U*((y+5*t)*U-2*V), 'simple times')
    gradients = [90*(x**2+t), 120, 40*x*(x**2+3*t), 144*x]
    for z, g in zip((b,d,a,c), gradients):
        zero(F.diff(z).subs({a:0,c:0}) - g, 'contact variation')
    zero(s.discriminant(B,t) - 49589822592000*(b**3+2*d**2)*(12*b**3-d**2)**4,
         'all multiple B times')
    zero(s.resultant(A,B,t) + 2460375*(b**3+2*d**2)**2*(49*b**3-2*d**2),
         'all shared A,B times')
    print('Even slice: direct sextic discriminant, two degeneracy loci and four derivatives PASS')


def slopes():
    # At a fixed odd slope L, the same quadratic and linear equations must both hold.
    q = 6*t**2 - 4*L*t - L**2 - 30*b
    h = (L+2*t)*U - 2*V
    zero(q + (L+2*t)**2 - 10*U, 'odd quadratic')
    zero(6*h - L*q - (4*(L**2+18*b)*t + L**3 + 12*b*L - 36*d), 'odd linear')
    zero(s.discriminant(q,t) - 40*(L**2+18*b), 'exceptional denominator')
    require(s.expand((M+4*t)**2-10*U).coeff(t,2) == 6, 'even degree')
    # Direct determinant tests for the mean and half-gap rows, omitting unit factors.
    N, J = s.symbols("N J")
    zero(s.det(s.Matrix([[90*M,120],[90*N,120]])) - 10800*(M-N), 'even pivot')
    zero(s.det(s.Matrix([[40*L,144],[40*J,144]])) - 5760*(L-J), 'odd pivot')
    print('Slope separation, including zero linear coefficient, and both determinants PASS')


def fibres():
    # At a clean root of B the cubic double root has y=2V/U-5t.
    # Eliminate t over Q, not by testing only rational contact times.
    Q = s.Rational
    rows = [(Q(1,3),Q(2,3),3),(-Q(1,2),Q(1,4),2),(Q(1,8),-Q(7,32),1)]
    ratios = set()
    for i,j,k in rows:
        ratios.add(j**2/i**3)
        sub = {b:i,d:j}
        clean = s.exquo(B.subs(sub), (t-1)**k, t)
        require(s.degree(clean,t) == 6-k and clean.subs(t,1) != 0, 'order')
        bad = (A*U).subs(sub)*clean.diff(t)
        require(s.degree(s.gcd(clean,bad),t) == 0, 'unclean root')
        dirs = s.resultant(clean, ((L+2*t)*U-2*V).subs(sub), t)
        require(s.degree(dirs,L) == 6-k and s.discriminant(dirs,L) != 0, 'overlapping slopes')
        m = 2*k
        origin = A.subs(sub)
        while origin.subs(t,1) == 0:
            origin = origin.diff(t)
            m += 1
        require(m == (3 if k == 1 else 6), 'total cluster size')
        print(f'Bad time 1: b={i}, d={j}; multiplicity {m}; {6-k} distinct usable directions PASS')
    require(ratios == {12,-Q(1,2),Q(49,2)}, 'exceptional invariants')
    # At y=0 the linear slope equation really can be 0=0.
    zero((6*t**2-4*L*t-L**2-30*b).subs({L:3,b:-Q(1,2)})-6*(t-1)**2, 'double pivot')


def matches():
    # Test the sign selection including exact ties (both orientations available).
    n = 0
    for signs in product(({1},{-1},{1,-1}), repeat=3):
        for mids in product(range(3), repeat=3):
            if len(set(mids)) == 1:
                continue
            require(any(sum(z in group for group in signs) >= 2 for z in (-1,1)), 'orientation')
            require(any(mids[i] != mids[j] for i in range(3) for j in range(i)), 'mean pair')
            n += 1
    # Negative control: with only two projections a mixed switch can be undetectable.
    p, q = (1,2), (1,-2)
    require(p != q and p != tuple(-v for v in q) and
            all({v,-v} == {w,-w} for v,w in zip(p,q)), 'two-probe control')
    require(abs(sum(p)) != abs(sum(q)), 'third direction')
    print(f'{n} orientation/mean tests with ties and two-probe negative control PASS')


if __name__ == '__main__':
    pure()
    even()
    slopes()
    fibres()
    matches()
