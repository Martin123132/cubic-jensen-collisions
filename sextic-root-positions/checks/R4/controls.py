"""Exact R4 checks. Gaussian integers, no numerical root finder or Lean transcript."""
from collections import Counter
from itertools import permutations
from random import Random

rng = Random(104729)
zero = (0, 0)


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def scale(k,a):
    return k*a[0], k*a[1]


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def sq(a,b=zero):
    return (a[0]-b[0])**2+(a[1]-b[1])**2


def poly(roots):
    p = [(1,0)]
    for z in roots:
        p = [add(a,mul(scale(-1,z),b)) for a,b in zip(p+[zero],[zero]+p)]
    return p


def evaluate(p,w):
    f = zero
    for a in p:
        f = add(mul(f,w),a)
    return f


def boundary_checks():
    centres = circles = 0
    for n in range(1,26):
        for _ in range(18):
            r = rng.randrange(1,20)
            u = [(rng.randrange(-90,91),rng.randrange(-70,71)) for i in range(n)]
            if n>1:
                u[-1]=u[0]
            # Candidate radius = a/n. Avoid every closed annulus by squared tests.
            radii = []
            for z in u:
                for k in range(n):
                    a = ((2*k+1)*n+k+1)*r
                    require(n*r < a <= 2*n*n*r, "fence endpoints")
                    circles += 1
                    if all(not (a-n*r)**2 <= n*n*sq(z,x) <= (a+n*r)**2 for x in u):
                        radii.append(a)
                        break
                else:
                    raise ArithmeticError("no free circle")
            def tag(w):
                return tuple(n*n*sq(x,w)<a*a for x,a in zip(u,radii))
            v=[add(z,rng.choice([(r,0),(-r,0),(0,r),(0,-r),zero])) for z in u]
            rng.shuffle(v)
            tagsU,tagsV=list(map(tag,u)),list(map(tag,v))
            require(Counter(tagsU)==Counter(tagsV),"tag multiplicity")
            for z,s in zip(u,tagsU):
                for w,t in zip(v,tagsV):
                    if s==t:
                        require(sq(z,w)<=(2*n*r)**2,"matching cost")
            centres+=n
    print(f"Closed-disc controls, degrees 1-25: {centres} centres; {circles} candidate circles PASS")


def bottleneck2(a,b):
    d=[[sq(x,y) for y in b] for x in a]
    return min(max(d[i][j] for i,j in enumerate(s)) for s in permutations(range(len(a))))


def signed(a,k):
    return [scale(k,z) for z in a]


def source():
    z,w=[(rng.randint(-4,4),rng.randint(-4,4)) for _ in range(2)]
    v = rng.choice([zero,z,w,(-2,3)])
    return [(20,0),(-20,0),z,w,v,scale(-1,add(z,add(w,v)))]


def sextic_checks():
    # Coordinates are in units of 1/20. No rounding is used.
    R=20
    cap=12**5*2*sum(21**i for i in range(5))
    samples = [[zero]*6,[(20,0)]+[(-4,0)]*5,[(20,0)]*3+[(-20,0)]*3,
               [(0,20),(0,-20),zero,zero,zero,zero]]
    for j in range(120):
        a=source() if j>=len(samples) else samples[j]
        b=rng.choice([source(), signed(a,-1),a,samples[j%4]])
        p=poly(a)
        require(p[1]==zero and max(map(sq,a))<=R**2,"centred and bounded")
        require(all(sq(c)<=400*R**(2*i) for i,c in enumerate(p)), "coefficient cap")
        options=[]
        for sign in (1,-1):
            y=signed(b,sign)
            q=poly(y)
            D2=max(sq(c,d)*R**(12-2*i) for i,(c,d) in enumerate(zip(p,q)))
            B2=bottleneck2(a,y)
            options.append((B2,D2))
            if max(map(sq,a))==R**2:
                require(B2**5*R**2<=cap**2*D2,"oriented")
            for lam in (1,3,11):
                require(bottleneck2(signed(a,lam),signed(y,lam))==lam**2*B2,"dilation")
            for w in [(0,0),(10,0),rng.choice(a),(275,130),(-76,211)]:
                distances=[sq(w,z) for z in a]
                product=sq(evaluate(p,w))
                if max(map(sq,a))==R**2:
                    require(4*max(distances)>=R**2, "missing large factor")
                    require(4*product>=min(distances)**5*R**2, "five-factor inequality")
                require(sq(evaluate(p,w),evaluate(q,w))<=(cap//(12**5*2))**2*D2, "evaluation")
        if max(map(sq,a))==R**2:
            require(min(t[0] for t in options)**5*R**2 <=
                    cap**2*min(t[1] for t in options),"both global signs")
    a=[(-1,0),(-1,0),(1,0),(1,0),zero,zero]
    b=[(-1,0),(1,0)]+[zero]*4
    require(set(a)==set(b) and poly(a)[1]==poly(b)[1]==zero and
            bottleneck2(a,b)==bottleneck2(a,signed(b,-1))==1,"support-only false control")
    print("120 ordered sextic pairs; 240 orientations; 720 dilations; 1200 evaluations PASS")
    print("Equal-support, unequal-multiplicity control: both signed costs 1, not 0 PASS")


if __name__ == "__main__":
    boundary_checks()
    sextic_checks()
