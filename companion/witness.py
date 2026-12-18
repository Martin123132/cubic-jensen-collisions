"""Suggest integer witnesses. No numerical claim from this file is trusted."""
import sys
from time import monotonic
from gmpy2 import get_context, mpfr as R

get_context().precision = 256
D = 1 << 48


def improve(n, c, y):
    for _ in range(18):
        u, v, w, z = R(0), R(0), R(0), R(1)
        for j in range(n):
            u, v, w, z = v, w, z, y*z - (3*j*c*w - j*(j-1)*v)/4
        # At the final step u,v,w,z are P_(n-3),...,P_n.
        h, k = n*w, -3*n*(n-1)*v/8
        l, m = (n-1)*v, -3*(n-1)*(n-2)*u/8
        det = h*m-k*l
        dy, dc = (k*w-m*z)/det, (l*z-h*w)/det
        y, c = y+dy, c+dc
        if abs(dy)+abs(dc) < R('1e-31'):
            return c, y
    raise ArithmeticError((n, c, y))


if __name__ == '__main__':
    start = monotonic()
    print('n,c48,y49')
    hist = []
    for n in range(3, 1026):
        if monotonic()-start > 180:
            sys.exit('time limit')
        if n < 5:
            c, y = (R('0.53'),R('0.63')) if n == 3 else (R('0.895'),R('1.27'))
        else:
            c, y = (2*a-b for a,b in zip(hist[-1],hist[-2]))
        c, y = improve(n, c, y)
        print(n, int(round(D*c)), int(round(2*D*y)), sep=',')
        hist.append((c,y))
