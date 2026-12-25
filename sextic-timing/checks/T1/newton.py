"""Independent integer checks of the chart, scaling and the pivot. Standard library only."""
from math import factorial, prod, comb

NORM = -prod(i**i for i in range(1, 7))


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def heat(f, u):
    return [sum(f[i+2*j] * (factorial(i+2*j)//(factorial(i)*2**j*factorial(j))) * u**j
                for j in range((6-i)//2+1)) for i in range(7)]


def determinant(rows):
    # Bareiss elimination, also covering zero pivots and singular matrices.
    a = [list(r) for r in rows]
    n, sign, last = len(a), 1, 1
    for k in range(n-1):
        pivot = next((i for i in range(k,n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k],a[pivot] = a[pivot],a[k]
            sign *= -1
        for i in range(k+1,n):
            for j in range(k+1,n):
                z = a[k][k]*a[i][j]-a[i][k]*a[k][j]
                a[i][j], rem = divmod(z, last)
                check(not rem, 'inexact division')
        last = a[k][k]
    return sign*a[-1][-1]


def disc(f):
    coeff = list(reversed(f)) + [0]*4
    sums = [6]
    for j in range(1,11):
        sums.append(-j*coeff[j]-sum(coeff[u]*sums[j-u] for u in range(1,j)))
    return determinant([sums[i:i+6] for i in range(6)])


def source(a,b,c,d):
    return [40*a*a+120*d,144*c,90*b,40*a,0,0,1]


def pivot():
    # The Sylvester matrix has size 11 and entries affine in b and c.
    # 12 values in either variable suffice. Extract the b-derivative at 0
    # by Newton forward differences: coeff of b in binom(b,i) = (-1)^(i-1)/i.
    for c in range(-5,7):
        vals = [disc(heat(source(0,b,c,0),1)) for b in range(12)]
        check(vals[0] == NORM*(1+72*c**2+432*c**4-6912*c**6),'constant')
        derivative = 0
        for i in range(1,12):
            vals = [y-x for x,y in zip(vals,vals[1:])]
            derivative += (-1)**(i-1)*(factorial(11)//i)*vals[0]
        check(derivative == factorial(11)*NORM*12960*c**4, 'linear pivot')
    print('Independent Newton sums: 12 x 12 pivot interpolation PASS')


def translation():
    count = 0
    for a,b,c,d in [(0,0,0,0),(0,0,0,1),(0,-2,0,2),(0,3,0,18),
                    (0,2,0,-14),(0,0,1,0),(1,-2,3,4),(-3,2,-2,0)]:
        f = source(a,b,c,d)
        for t in range(-8,8):
            direct = disc(heat(f,t))
            for u in (-100,0,7):
                check(disc(heat(heat(f,u),t-u)) == direct,'translation sign')
                count += 1
            for lam in (2,3):
                g = source(lam**3*a,lam**4*b,lam**5*c,lam**6*d)
                check(disc(heat(g,t*lam**2)) == lam**30*direct,'scale')
                count += 1
            check(disc(heat(source(-a,b,-c,d),t)) == direct,'reflection')
            count += 1
    print(f'Heat shifts, spatial dilations and reflections: {count} identities PASS')


def example():
    # Degree in t <= 15. Recover the fifth coefficient from integer samples
    # by Lagrange interpolation, clearing a common 15! denominator.
    for c in range(-5,7):
        f = source(0,0,c,1)
        r5 = 0
        for i in range(16):
            num = [1]
            for j in range(16):
                if j != i:
                    num = [p-j*q for p,q in zip([0]+num,num+[0])]
            r5 += disc(heat(f,i))*num[10]*(-1)**(15-i)*comb(15,i)
        check(r5 == factorial(15)*NORM*72*c*c, 'quadratic observation')
    print('Even example: 192 determinant evaluations, row five = 72*s^2 PASS')


if __name__ == '__main__':
    pivot()
    translation()
    example()
