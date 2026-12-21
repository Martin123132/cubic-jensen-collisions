"""Integral multiplier checks using only integer arithmetic."""
from math import gcd


def check(condition, tag):
    if not condition:
        raise ArithmeticError(tag)


class Order:
    """Power basis over Z/(p^s). Use integral convolution followed by monic division."""

    def __init__(self, p, t, s, label):
        self.p, self.e, self.q, self.b = p, p**t, p**s, label
        self.one = self.scalar(1)
        self.x = [0, 1] + [0]*(self.e-2)
        self.diagonal = self.traces()

    def scalar(self, c):
        return [c % self.q] + [0]*(self.e-1)

    def scale(self, v, c):
        return [(c*x) % self.q for x in v]

    def minus(self, v, w):
        return [(x-y) % self.q for x, y in zip(v,w)]

    def reduce(self, d):
        e, q = self.e, self.q
        for i in range(len(d)-1, e-1, -1):
            z = d[i] % q
            d[i-1] -= self.b*e*z
            d[i-e] -= self.p*z
        return [x % q for x in d[:e]]

    def mul(self, v, w):
        # Pack with sufficiently wide limbs that convolution has no carries.
        size = ((self.e*self.q*self.q).bit_length()+7)//8
        def pack(x):
            return int.from_bytes(b''.join(z.to_bytes(size, 'little') for z in x), 'little')
        data = (pack(v)*pack(w)).to_bytes(size*(2*self.e-1), 'little')
        return self.reduce([int.from_bytes(data[i:i+size], 'little')
                            for i in range(0,len(data),size)])

    def shift(self, v):
        return self.reduce([0]+v)

    def power(self, x, k):
        y = self.one
        while k:
            if k % 2:
                y = self.mul(y,x)
            k //= 2
            if k:
                x = self.mul(x,x)
        return y

    def inverse(self, x):
        # Newton inversion in the local algebra, no division by a uniformizer.
        y = self.scalar(pow(x[0],-1,self.q))
        for _ in range((self.e*self.q.bit_length()).bit_length()+1):
            z = self.mul(x,y)
            if z == self.one:
                return y
            y = self.mul(y, self.minus(self.scalar(2),z))
        raise ArithmeticError("inverse did not converge")

    def weight(self, c):
        v = self.minus(self.x,self.scalar(c))
        v[-1] = (-c*c*(self.e//self.p)) % self.q
        return v

    def traces(self):
        # Trace of X^i is sum over j of coefficient j in X^(i+j).
        e = self.e
        powers = [self.one]
        for _ in range(2*e-2):
            powers.append(self.shift(powers[-1]))
        return [sum(powers[i+j][j] for j in range(e)) % self.q for i in range(e)]

    def trace(self, v):
        return sum(x*y for x,y in zip(v,self.diagonal)) % self.q

    def pairing(self, v, count):
        result = []
        for _ in range(count):
            result.append(self.trace(v))
            v = self.shift(v)
        return result

    def radical(self, v):
        return not any(self.pairing(v,self.e))


def period_check(B, u, t, s):
    p = B.p
    ring, visible = None, None
    x = u
    for h in range(s+t):
        err = B.minus(x,B.one)
        if visible is None and B.radical(err):
            visible = h
        if x == B.one:
            ring = h
            break
        x = B.power(x,p)
    return visible,ring


def bad_input(A, B, cubed, delta):
    # Find a literal cubic input, not merely a nonzero pairing.
    i = next(i for i,x in enumerate(delta[:A.e]) if x)
    for const in (0,1,-1):
        z = A.scalar(const)
        z[i] = (z[i]+1) % A.q
        src = A.trace(A.power(z,3))
        tgt = B.trace(B.mul(cubed,B.power(z,3)))
        if src != tgt:
            return i,const,src,tgt
    raise ArithmeticError("polarization witness not found")


def check_digit(p,t,s,a,b,c,exhaust=False):
    A,B = Order(p,t,s,a),Order(p,t,s,b)
    wa,wb = B.weight(a),B.weight(b)
    u = B.mul(wa,B.inverse(B.scale(wb,c**3)))
    check(a % p == b*pow(c,3,p) % p and a % p != b % p,"bad labels")
    check(period_check(B,u,t,s) == (s-1,s+t-1),"orders")
    K,J = pow(3,-1,p**(2*t)),pow(3,-1,p**(3*t))
    k0 = pow(3,-1,p**(s-2))
    ref = A.pairing(A.one,3*B.e-2)
    image = None
    witness = None
    for k in (K,J,k0):
        v = B.scale(B.power(u,k),c)
        if k == K:
            image = v
        cubed = B.power(v,3)
        delta = B.minus(B.mul(cubed,wb),wa)
        # Each triple of basis indices contributes only via their sum.
        errors = B.minus(B.pairing(cubed,len(ref)),ref)
        check((not any(errors)) == ((3*k-1) % p**(s-1) == 0),"cubic test")
        check((not any(delta)) == ((3*k-1) % p**(s+t-1) == 0),"ring test")
        if k == K:
            check(gcd(B.q,*delta) == p**(t+1),"content")
            check(delta[0] % p**(t+2) != 0,"unit after stripping exact p power")
        if k == k0:
            witness = bad_input(A,B,cubed,errors)
            if a == -1 and b == 1:
                check(errors[0] == 0 and witness[:2] == (1,1), "constant-input trap")
                print(f"  trap: source=target={ref[0]} at 1, not at 1+X")
    if exhaust:
        # Iterate all powers via a fixed step, checking the complete triple table.
        x,step = B.scalar(c**3),B.power(u,3)
        seen = [0,0]
        for k in range(p**(s+t-1)):
            works = B.pairing(x,len(ref)) == ref
            strong = B.mul(x,wb) == wa
            check(works == ((3*k-1)%p**(s-1) == 0),("cycle",k))
            check(strong == ((3*k-1)%p**(s+t-1) == 0),("strong",k))
            seen[0] += works
            seen[1] += strong
            x = B.mul(x,step)
        check(seen == [p**t,1] and x == B.scalar(c**3),"full cycle")
        print(f"  cycle {p**(s+t-1)} exponents: trace={seen[0]} strong={seen[1]}")
    i,d,left,right = witness
    print(f"  s={s}: powers={s-1},{s+t-1}; defect p^{t+1}; "
          f"failed k={k0} at X^{i}{d:+}: source={left} target={right}")
    # Change the scalar lift within its fixed residue class.
    other = c+p
    alt = B.mul(wa,B.inverse(B.scale(wb,other**3)))
    check(B.scale(B.power(alt,K),other) == image, "change of scalar lift")
    return image,3*len(ref)


def main():
    rows = sums = compatible = 0
    for p,t,a,b,c in [(5,1,2,1,3),(7,1,1,6,3),(5,2,7,1,8),(7,2,9,12,3),
                      (13,2,24,3,2),(11,1,8,1,2),(5,3,2,1,-2),(7,3,1,6,10),
                      (5,1,-1,1,-1),(7,1,-1,1,-1),(11,1,-1,1,-1),(13,1,-1,1,-1)]:
        print(f"p={p} t={t} a={a} b={b} c={c} K={pow(3,-1,p**(2*t))} J={pow(3,-1,p**(3*t))}")
        prev = None
        for s in range(t+2,2*t+2):
            image,n = check_digit(p,t,s,a,b,c,exhaust=(p**(s+t-1) <= 16000))
            if prev is not None:
                check([x % p**(s-1) for x in image] == prev,"compatibility")
                compatible += 1
            prev = image
            rows += 1
            sums += n
    B = Order(7,2,5,1)
    u = B.mul(B.weight(8),B.inverse(B.weight(1)))
    check(period_check(B,u,2,5) == (2,4),"same-label control")
    print("Equal labels p=7 t=2 s=5 a=8 b=1 c=1: powers=2,4 instead of 4,6")
    print(f"PASS: {rows} levels, {sums} targeted tensor index sums, {compatible} adjacent reductions.")


if __name__ == "__main__":
    main()
