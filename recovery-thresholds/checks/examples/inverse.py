"""Exact inverse for rational summaries. Supply s1,s3,s4,...,sn (omit s2).

Example: py -3.13 inverse.py 6 0 -60 0 0 960
Returned pairs (A,B) mean A+B*a for one COMMON choice of a with a^2 given.
No root-finding. This test recognizes the cubic family, not all possible inputs.
"""
import argparse
from fractions import Fraction as Q
from math import comb, factorial as fac, prod


def reference(n):
    """Canonical monic coefficients c_0,c_3,...,c_(3 floor(n/3)), once per degree."""
    from flint import fmpz_mpoly_ctx, ctx
    ctx.threads = 1
    x, u = fmpz_mpoly_ctx.get(("x","u")).gens()
    A = [x**0, x, x*x+u]
    for m in range(2,n):
        A.append(x*A[-1]+m*u*A[-2]+m*(m-1)*A[-3])
    M = comb(n,2)
    lead = (-1)**M*prod(i**i for i in range(1,n+1))
    d = A[n].discriminant(0).to_dict()
    return [Q(int(d.get((0,M-3*l),0)),lead) for l in range(n//3+1)]


def recover(n, values, *, moments=True):
    """Rational data only; n>=3. Set moments=False for sparse c instead of s."""
    if not isinstance(n,int) or n<3 or len(values)!=n-1:
        raise ValueError("Need n>=3 and exactly n-1 values at indices 1,3,...,n.")
    if any(isinstance(x,float) for x in values):
        raise TypeError("Use exact rational numbers, not floats.")
    v = list(map(Q,values))
    M = comb(n,2)
    tau = (-v[0] if moments else v[0])/M
    if moments:
        s = [0,v[0],M*tau**2]+v[1:]
        c = [Q(1)]
        for i in range(1,n+1):
            c.append(-sum(c[i-k]*s[k] for k in range(1,i+1))/i)
    else:
        c = [Q(1),v[0],comb(M,2)*tau**2]+v[1:]
    a2 = (c[3]-comb(M,3)*tau**3)/comb(n,3)
    ref = reference(n)
    for i in range(4,n+1):
        predicted = sum(ref[l]*a2**l*comb(M-3*l,i-3*l)*tau**(i-3*l)
                        for l in range(i//3+1))
        if predicted != c[i]:
            raise ValueError(f"Outside cubic model: first mismatch at c_{i}.")
    # b_j = A_j + a*B_j. Keep the two parts separate even if a^2 is a square.
    coeff = []
    for j in range(n+1):
        b = Q(0)
        for k in range(j//3+1):
            if (j-3*k) % 2:
                continue
            i = (j-3*k)//2
            b += (Q(fac(n)//fac(n-j),2**i*fac(i)*3**k*fac(k))
                  *tau**i * a2**(k//2))
        coeff.append((Q(0),b) if j%2 else (b,Q(0)))
    return tau,a2,coeff


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int)
    cli.add_argument("values",nargs="+",help="Indices 1,3,...,n in that order.")
    cli.add_argument("--coefficients",action="store_true",help="Record c instead of moments s.")
    args = cli.parse_args()
    try:
        tau,a2,source = recover(args.n,args.values,moments=not args.coefficients)
    except (ValueError,ZeroDivisionError) as exc:
        cli.error(str(exc))
    print(f"tau = {tau}, a^2 = {a2}. Choose the same a throughout.")
    if not a2:
        print("Pure shifted Hermite source. The two signs coincide.")
    for j,(A,B) in enumerate(source):
        if A or (B and a2):
            print(f"x^{args.n-j}: {A}" if not B else f"x^{args.n-j}: ({B})*a")
