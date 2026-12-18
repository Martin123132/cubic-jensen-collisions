"""Prove finite signs using only integers and Fractions, independent of witness.py."""
import csv
from fractions import Fraction as Q
from pathlib import Path
from time import monotonic
from gmpy2 import mpz

D = 1 << 48
W = 4096


def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def signs(n, C, Y):
    # Evaluate simultaneously at Y-W and Y+W, using B_j=(2D)^j P_j.
    L, U = mpz(Y-W), mpz(Y+W)
    x, y, z = a, b, c = mpz(0), mpz(0), mpz(1)
    A, B = mpz(3*C*D), mpz(2*D**3)
    for j in range(n):
        if j <= n-2:
            need(z > 0, (n,C,'Taylor',j))
        f, h = j*A, j*(j-1)*B
        x, y, z = y, z, L*z-f*y+h*x
        a, b, c = b, c, U*c-f*b+h*a
    need(y < 0 < b, (n,C,'critical bracket'))
    return c, c-2*W*n*b


def check():
    start = monotonic()
    with Path(__file__).with_name('brackets.csv').open(encoding='ascii',newline='') as f:
        rows = list(csv.reader(f))
    need(rows[0] == ['n','c48','y49'] and len(rows) == 1024, 'header/length')
    last = 0
    bounds, gaps, scaled = {}, [], {}
    for i,row in enumerate(rows[1:],3):
        need(monotonic()-start < 180, 'time limit')
        n, C, Y = map(int,row)
        need(n == i and C-1 > last, ('order',i))
        last = C+1
        need(signs(n,C-1,Y)[1] > 0, ('lower c', n))
        need(signs(n,C+1,Y)[0] < 0, ('upper c', n))
        bounds[n] = ((C-1)**3, (C+1)**3)
        if n >= 5:
            lo = bounds[n][0]-2*bounds[n-1][1]+bounds[n-2][0]
            hi = bounds[n][1]-2*bounds[n-1][0]+bounds[n-2][1]
            need(lo > 0, ('second difference',n-1))
            gaps.append((lo,n-1))
            scaled[n-1] = ((n-1)**3*lo**2, (n-1)**3*hi**2)
        if n == 1024:
            for c in (Q(C-1,D),Q(C+1,D)):
                s = 24-3*c/2
                need(abs(s-Q(78,100)) < Q(1,2048), 'anchor s')
                for y in (Q(Y-W,2*D),Q(Y+W,2*D)):
                    x = 2*(y-192+8*s)
                    need(abs(x+Q(1738,1000)) < Q(1,1024), 'anchor x')
            print('anchor 1024: strict rational overlap passed',flush=True)
    for center,(lb,ub) in scaled.items():
        if center != 4:
            need(lb > scaled[4][1], ('minimum',center))
        if center != 13:
            need(ub < scaled[13][0], ('maximum',center))
    for center,left,right in [(4,2895322,2895323),(13,3375641,3375642)]:
        lb,ub = scaled[center]
        need(left**2*D**6 < lb*10**12 < ub*10**12 < right**2*D**6, ('range',center))
        print('scaled curvature at',center,'strictly between',left,'and',right,'millionths')
    need(2905**2*1025**3 > 2900**2*1026**3 and 336**2*1025**3 < 337**2*1024**3,'tails')
    print('unique finite minimum at 4 and maximum at 13; tail factors passed')
    lo,n = min(gaps)
    print('degrees 3..1025:',len(bounds),'first contacts,',len(gaps),'second differences')
    print('smallest certified lower bound at center',n,':',Q(lo,D**3))
    print('decimal for orientation only:',float(Q(lo,D**3)))
    print('PASS')


if __name__ == '__main__':
    check()
