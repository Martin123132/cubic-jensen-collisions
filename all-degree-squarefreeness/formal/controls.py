"""Independent endpoint arithmetic and small kernel controls, not a full second sweep."""
import argparse
import math
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
import os

ROOT=Path(__file__).resolve().parent
JOIN=10**9
LAST=10726905040
LIMIT=720751


def prime_divisors(bound):
    # A plain Eratosthenes table, unrelated to the Lean 'keep' test.
    a=bytearray(bound+1)
    for p in range(2,bound+1):
        if not a[p]:
            yield p
            if p*p<=bound:
                a[p*p::p]=bytes([1])*((bound-p*p)//p+1)


def largest(lo,hi,primes):
    # Fully factor each number, remembering the largest prime encountered.
    rest=list(range(lo,hi+1))
    top=[1]*len(rest)
    for p in primes:
        if p*p>hi:
            break
        first=((lo+p-1)//p)*p
        for n in range(first,hi+1,p):
            j=n-lo
            assert rest[j]%p==0
            top[j]=p
            while rest[j]%p==0:
                rest[j]//=p
    return [max(r,t) for r,t in zip(rest,top)]


def initial(primes):
    fac=largest(1,LIMIT,primes)
    missing=[]
    p=79
    for n in range(82,LIMIT+1):
        if fac[n-1]==n:
            p=n
        d=n-p
        assert n//p==1 and (12*d+1)%p and p>=41 and d<120
        while d>3:
            z=max(40,d*(d-1)+2)
            j=next((j for j in range(d) if fac[n-j-1]>z),d)
            if j==d:
                missing.append(n)
                break
            assert n%fac[n-j-1]==j
            d=j
    text=(ROOT/'A00Engine.lean').read_text(encoding='utf8')
    listed=[int(x) for x in re.search(r'def exceptions : List Nat := \[([\d, ]+)\]',text)[1].split(',')]
    assert len(listed)==77 and len(missing)==29 and set(missing)<=set(listed)
    assert 125 in missing and 17577 in listed
    print('Initial rows: 720670 checked, 29 requiring exceptions; all covered by the 77-name list.')


def sample(a,b,primes,lim):
    z=a-400
    fac=largest(z,b,primes)
    worst=[]
    for cut,span in lim:
        prev=None
        high=0
        for n,p in enumerate(fac,z):
            assert n%p==0
            if (p>cut if cut else p==n):
                prev=(n,p)
            if n>=a:
                assert prev and n-prev[0]<=span and n%prev[1]<=span
                if cut==0:
                    assert n//prev[1]==1
                high=max(high,n-prev[0])
        worst.append(high)
    return worst


def windows(primes):
    total=0
    for a,b,lim in [
        (LIMIT+1,JOIN,[(0,281),(100000,42),(4096,15),(512,6),(40,2)]),
        (JOIN+1,LAST,[(0,381),(145000,22),(4096,9),(74,2)])]:
        worst=[0]*len(lim)
        jobs=0
        for lo in range(a,b+1,200000000):
            jobs+=1
            hi=min(lo+199999999,b)
            assert lo+4095<hi-4095
            for left,right in [(lo,lo+2047),(lo+200000-1024,lo+200000+1023),(hi-2047,hi)]:
                gaps=sample(left,right,primes,lim)
                worst=list(map(max,zip(worst,gaps)))
                total+=right-left+1
        print(a,b,'jobs',jobs,'sample maxima',worst)
    assert total==54*6144
    print('Checked',total,'window targets, not a complete second window sweep.')


SMALL="""import A00Engine
open CubicHeat.Sieve

example : strip 7 49 = 7 := by decide +kernel
example : strip 7 (7^9*11) = 11 := by decide +kernel
example : pass 28 (fill 28 #[] 15) 7 =
    #[4,29,30,31,32,33,34,5,36,37,38,39,40,41,6] := by decide +kernel
example : pass 29 (fill 29 #[] 7) 7 = #[29,30,31,32,33,34,5] := by decide +kernel
example : covers #[43,11,5,23] 43 46 0 3 = true := by decide +kernel
example : covers #[43,11,5,23] 43 46 0 2 = false := by decide +kernel
example : covers #[11,5,23] 44 46 0 3 = false := by decide +kernel
example : covers #[41] 82 82 40 0 = true := by decide +kernel
example : covers #[41] 82 82 41 0 = false := by decide +kernel
example : covers #[41] 82 82 0 0 = false := by decide +kernel
example : scan #[43] 43 43 0 3 0 0 2 = false := by decide +kernel
example : trail #[] 125 4 0 = false := by decide +kernel
example : trail #[] 125 3 0 = true := by decide +kernel
example : partLo true 4 + partLen true 4 = 1000000001 := by decide +kernel
example : partLo false 48 + partLen false 48 = 10726905041 := by decide +kernel
"""


def small(lean):
    flags=sp.BELOW_NORMAL_PRIORITY_CLASS | sp.CREATE_NO_WINDOW if os.name=='nt' else 0
    with tempfile.TemporaryDirectory(prefix='L18-small-') as tmp:
        work=Path(tmp)
        (work/'A00Engine.lean').write_bytes((ROOT/'A00Engine.lean').read_bytes())
        env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(work))
        for cmd in (['-o','A00Engine.olean','A00Engine.lean'],['--stdin']):
            r=sp.run([lean,'-j1','-M','1800',*cmd],input=SMALL.encode('utf8'),cwd=work,
                     stdout=sp.PIPE,stderr=sp.STDOUT,env=env,timeout=90,creationflags=flags)
            if r.returncode or r.stdout.strip():
                raise RuntimeError(r.stdout.decode('utf8')[:2000])
    print('Kernel boundary controls:',SMALL.count('example :'))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Do not use Python optimization.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    args=parser.parse_args()
    primes=list(prime_divisors(math.isqrt(LAST)))
    initial(primes)
    windows(primes)
    small(str(Path(shutil.which(args.lean)).absolute()))
