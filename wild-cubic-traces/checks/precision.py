"""Exact cubic trace checks independent of the formal proof."""
from math import gcd


def require(ok, what):
    if not ok:
        raise AssertionError(what)


class Algebra:
    def __init__(self, p, t, a, s):
        self.p, self.e, self.a, self.q = p, p**t, a, p**s
        self.one = self.scalar(1)
        self.x = self.shift(self.one)

    def scalar(self, a):
        return [a % self.q] + [0] * (self.e - 1)

    def shift(self, v):
        # X times a column, reduced by the monic trinomial.
        w = [(-self.p * v[-1]) % self.q] + v[:-1]
        w[-1] = (w[-1] - self.e * self.a * v[-1]) % self.q
        return w

    def trace(self, v):
        # Sum the actual diagonal entries of multiplication by v.
        ans = 0
        for i in range(self.e):
            ans += v[i]
            v = self.shift(v)
        return ans % self.q

    def sub(self, v, w):
        return [(x-y) % self.q for x, y in zip(v, w)]

    def mul(self, v, w):
        z = [0] * self.e
        for x in v:
            if x:
                for i, y in enumerate(w):
                    z[i] += x * y
            w = self.shift(w)
        return [x % self.q for x in z]

    def power(self, v, n):
        w = self.one
        while n:
            if n & 1:
                w = self.mul(w, v)
            v = self.mul(v, v)
            n //= 2
        return w

    def weight(self, c, full=True):
        z = self.sub(self.x, self.scalar(c))
        if full:
            z[-1] = (-(self.e // self.p) * c**2) % self.q
        return z

    def cube_lift(self, a, c, s):
        # Simultaneously lift a root and an inverse derivative.
        v = self.scalar(c)
        w = self.weight(self.a)
        target = self.weight(a)
        d = self.scalar(pow(-3 * self.a * c**2, -1, self.p))
        for _ in range((self.e*s).bit_length()+1):
            error = self.sub(self.mul(w, self.power(v, 3)), target)
            if not any(error):
                require(v[0] % self.p != 0, "singular substitution")
                return v
            v = self.sub(v, self.mul(d, error))
            deriv = self.mul(self.scalar(3), self.mul(w, self.mul(v, v)))
            d = self.mul(d, self.sub(self.scalar(2), self.mul(deriv, d)))
        raise AssertionError("root did not lift")


def tensor(p, t, a, b, s):
    A, B = Algebra(p,t,a,s), Algebra(p,t,b,s)
    ratio = a * pow(b, -1, p) % p
    if s <= t+1:
        v = B.one
        r = a * pow(b, -1, B.q) % B.q
    else:
        c = next(c for c in range(1,p) if c**3 % p == ratio)
        v = B.cube_lift(a, c, s)
        r = 1
    # A triple of basis vectors depends only on the sum of indices.
    left, right = A.one, B.power(v, 3)
    for k in range(3*A.e-2):
        x, y = A.trace(left), B.trace(right)
        require(x == y * pow(r, k, B.q) % B.q, (p,t,a,b,s,k,x,y))
        if s <= t:
            require(x == 0, "early nonzero value")
        if s == t+1 and k == 0:
            require(x != 0, "first digit missing")
        left, right = A.shift(left), B.shift(right)
    return 3*A.e-2


def correction(p,t,a,b):
    s = 2*t+1
    A, B = Algebra(p,t,a,s), Algebra(p,t,b,s)
    def defect(full):
        return (A.trace(A.shift(A.weight(b, full))) -
                B.trace(B.shift(B.weight(a, full)))) % A.q
    require(defect(True) == 0, "corrected identity")
    bad = defect(False)
    require(bad == (a*a-b*b)*A.e**2 % A.q and bad != 0, "bad weight not rejected")
    return bad


def ring_test(p,t,a,b):
    e = p**t
    B = Algebra(p,t,b,t+2)
    def order(v):
        out = e*(t+2)
        for i, x in enumerate(v):
            if x:
                k = i
                while x % p == 0:
                    x //= p
                    k += e
                out = min(k,out)
        return out
    H = (t+1)*e
    # Test unequal labels at the old generator and at perturbed generators.
    for j in range(1, 2*e+1):
        y = B.sub(B.x, B.power(B.x,j+1))
        f = B.mul(B.power(y,e-1), B.sub(y,B.scalar(-e*a)))
        cost = order(B.sub(f, B.scalar(-p)))
        require(cost < H, ("unexpected high contact",p,t,j,cost))
        if j == 2*e:
            require(cost == H-1, "wrong boundary")
    return 2*e


def matching(p,t,b,step):
    # Independent digit search. Test all p increments and require uniqueness.
    e, s = p**t, 2*t+2
    a = b+p*step
    A, B = Algebra(p,t,a,s), Algebra(p,t,b,s)
    powers = [B.one]
    for _ in range(s*e):
        powers.append(B.shift(powers[-1]))

    def divisible(z, r):
        return all(x % p**max(0,(r-i+e-1)//e) == 0 for i,x in enumerate(z))

    def evaluate(y):
        v = B.mul(B.power(y, e-1), B.sub(y, B.scalar(-e*a)))
        return B.sub(v, B.scalar(-p))

    y = B.x
    for k in range(e, (t+1)*e+1):
        depth = (t+1)*e-1+k
        hits = []
        for d in range(p):
            w = [(u+d*x) % B.q for u,x in zip(y, powers[k+1])]
            if divisible(evaluate(w), depth+1):
                hits.append(w)
        require(len(hits) == 1, ("bad lift",p,t,k,len(hits)))
        y = hits[0]
    require(not any(evaluate(y)), "root missing")
    require(divisible(B.sub(y,B.x),e), "basis change not identity mod p")
    left, right = A.one, B.one
    for k in range(3*e-2):
        require(A.trace(left) == B.trace(right), ("wrong trace",p,t,k))
        left, right = A.shift(left), B.mul(y,right)
    return t*e+1, 3*e-2


def main():
    rows = 0
    for p,t,a,b in [(5,1,2,1),(5,2,2,1),(7,1,1,6),(7,2,1,6),
                    (7,2,9,12),(11,1,8,1),(13,1,8,1),(5,3,7,1)]:
        n = sum(tensor(p,t,a,b,s) for s in range(1,2*t+2))
        rows += n
        print(f"p={p:2} t={t} a={a:2} b={b:2} : {n:4} tensor index sums")
    print("Verified tensor index sums:", rows)
    print("Uncorrected weight rejected; defects:",
          [correction(p,t,a,1) for p,t,a in [(5,1,2),(5,2,2),(13,1,8),(5,3,2)]])
    print("Unequal-label generator tests:", sum(ring_test(p,t,1,2)
          for p,t in [(5,1),(7,1),(5,2),(7,2)]))
    for p in (5,7,11,13,17,19,31):
        classes = {tuple(sorted({(a*c**3)%p for c in range(1,p)})) for a in range(1,p)}
        require(len(classes) == gcd(3,p-1), "cube index")
        if p == 7:
            print("Middle labels at 7:", sorted(classes))
    for p,t,b,d in [(5,1,1,2),(5,2,2,1),(7,1,3,4),(7,2,5,8)]:
        lifts, sums = matching(p,t,b,d)
        print(f"Final digit: p={p} t={t} b={b} a={b+p*d}: {lifts} lifts; {sums} index sums")
    print("PASS: finite controls only.")


if __name__ == "__main__":
    main()
