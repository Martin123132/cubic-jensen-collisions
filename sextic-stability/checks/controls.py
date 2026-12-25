"""Offline exact controls, stdlib only. No row table or Lean-generated coefficients."""
from fractions import Fraction
from math import factorial


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def move(p, u):
    # exp((u/2) d^2/dx^2) in the ascending monomial basis.
    return [sum(p[i+2*j] * (factorial(i+2*j)//(factorial(i)*factorial(j)*2**j))
                * u**j for j in range((6-i)//2+1)) for i in range(7)]


def source(m, sign, t, corrupt=False):
    if m == 5:
        a, b, c, d = 8*t, sign*8*t, -t+sign*(0 if corrupt else 640)*t**2, 0
    else:
        a = -50*t**2 - sign*(0 if corrupt else 31375000)*t**7
        b, c, d = sign*20*t, 1-sign*62500*t**5, 49500*t**4
    return move([40*a*a+120*d,144*c,90*b,40*a,0,0,1], -100)


def disc(p):
    # Monic degree 6: disc = (-1)^15 Res(P,P'). Bareiss with row pivoting.
    a = p[::-1]
    b = [i*p[i] for i in range(6,0,-1)]
    mat = [[0]*i+a+[0]*(4-i) for i in range(5)]
    mat += [[0]*i+b+[0]*(5-i) for i in range(6)]
    prev, sign = 1, -1
    for k in range(10):
        if not mat[k][k]:
            r = next((i for i in range(k+1,11) if mat[i][k]), None)
            if r is None:
                return 0
            mat[k], mat[r] = mat[r], mat[k]
            sign = -sign
        row = mat[k]
        pivot = row[k]
        for i in range(k+1,11):
            line = mat[i]
            val = line[k]
            for j in range(k+1,11):
                line[j] = (pivot*line[j]-val*row[j])//prev
        prev = pivot
    return sign*mat[-1][-1]


def table(n):
    # Integral transform n! times the inverse evaluation matrix at consecutive nodes.
    nodes = range(-(n//2), n+1-n//2)
    basis = [1]
    columns = []
    for j,u in enumerate(nodes):
        columns.append([c*(factorial(n)//factorial(j)) for c in basis]+[0]*(n-j))
        basis = [x-u*y for x,y in zip([0]+basis,basis+[0])]
    return nodes,columns


def coefficients(values, columns):
    result = [0]*len(values)
    for col in columns:
        y = values[0]
        if y:
            result = [a+y*b for a,b in zip(result,col)]
        values = [b-a for a,b in zip(values,values[1:])]
    return result


def order(row):
    return next((i for i,a in enumerate(row) if a), None)


def suite(m, corrupt=False):
    # Each of the 11 determinant factors has u-degree <=3 and t-degree
    # <=14 (<=2 in the short family). These are upper bounds before cancellations.
    n, d = 33, (154 if m == 9 else 22)
    us,U = table(n)
    ts,T = table(d)
    norm = -4031078400000
    delta = []
    for t in ts:
        rows = []
        for sign in [1,-1]:
            p = source(m,sign,t,corrupt)
            row = coefficients([disc(move(p,u)) for u in us],U)
            require(not any(row[16:]) and row[15] == norm*factorial(n), "heat normalization")
            rows.append(row)
        delta.append([x-y for x,y in zip(*rows)])
    rec = [coefficients(list(col),T) for col in zip(*delta)]
    orders = [order(rec[15-i]) for i in range(1,16)]
    length = 15 if m == 5 else 10
    low = min(i for i in orders[:length] if i is not None)
    if corrupt:
        require(low < m, "damaged path should not retain the order")
        print(f"negative control m={m}: order {low} < {m} PASS")
    else:
        require(low == m, "wrong prefix order")
        jump = 7 if m == 5 else 3
        leading = Fraction(rec[15-jump][m],factorial(n)*factorial(d)*norm)
        expected = 14400*8**5 if m == 5 else Fraction(251*20**9,1024)
        require(leading == expected, "signed leading coefficient")
        if m == 9:
            require(orders[10] == 3, "eleventh row obstruction")
        print(f"m={m}, row {jump} leading coefficient {leading}, orders 1..15:")
        print(" ".join("-" if i is None else str(i) for i in orders))
    return 2*len(ts)*len(us)


def exact_inputs():
    count = 0
    for m in (5,9):
        for den in (1000,2000,4096,10000,10**6,10**10):
            t = Fraction(1,den)
            p,q = [source(m,s,t) for s in (1,-1)]
            for z in (p,q):
                for i,x in enumerate((-40,-20,-10,0,10,20,40)):
                    require((-1)**i*sum(c*x**j for j,c in enumerate(z))>0,"root signs")
                    count += 1
            for s in (1,-1):
                require(p[2]-s**2*q[2] == (1440 if m==5 else 3600)*t, "even gap")
                require(max(abs(a-s**i*b) for i,(a,b) in enumerate(zip(p,q))) >= t, "gap")
    return count


if __name__ == "__main__":
    print("Exact evaluations at seven root barriers:",exact_inputs())
    print("All record orders below are after the common heat shift -100; - means identically zero.")
    total = sum(suite(m,failed) for m in (5,9) for failed in (False,True))
    print("Exact Sylvester determinants:",total)
    print("PASS")
