"""Bounded, resumable native decision jobs. No supplied binaries are loaded."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess as sp
import time

ROOT=Path(__file__).resolve().parent
LEAN='6a10ac8c22beadecabdbb0919c2b50214762f91d'
STANDARD={'propext','Quot.sound','Classical.choice'}


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def evidence(i):
    return 'CubicHeat.Sieve.evidence%02d'%i


def native(i):
    return evidence(i)+'._native.native_decide.ax_1_1'


def bounds(i):
    if not i:
        return 82,720751
    if i<=5:
        lo,end=720752+(i-1)*200000000,1000000000
    else:
        lo,end=1000000001+(i-6)*200000000,10726905040
    return lo,min(end,lo+199999999)


def check_line(line,name,allowed):
    m=re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([^\]]+)\]",line)
    need(m,'bad axiom report: '+line[:250])
    found={x.strip() for x in m.group(1).split(',')}
    need(found-STANDARD==allowed,'unexpected axioms: '+str((found-STANDARD)^allowed))


def compute(work,lean,deadline):
    # work must be an empty directory or our own trusted checkpoint.
    work=work.resolve()
    bindir=lean.parent
    flags=sp.BELOW_NORMAL_PRIORITY_CLASS | sp.CREATE_NO_WINDOW if os.name=='nt' else 0
    env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=str(work),
             PATH=str(bindir)+os.pathsep+os.environ['PATH'])
    def run(*cmd,limit=450):
        rem=int(deadline-time.monotonic())
        need(rem>0,'native time budget reached')
        r=sp.run(cmd,env=env,cwd=work,stdout=sp.PIPE,stderr=sp.STDOUT,
                 encoding='utf-8',text=True,timeout=min(rem,limit),creationflags=flags)
        need(r.returncode==0,r.stdout[:1600] or str(r.returncode))
        return r.stdout.strip()

    banner=run(lean,'--version')
    need('version 4.34.0-rc2,' in banner and LEAN in banner,banner)
    suffix='.dll' if os.name=='nt' else '.so'
    lib=work/('Engine'+suffix)
    src=ROOT/'A00Engine.lean'
    (work/src.name).write_bytes(src.read_bytes())
    msg=run(lean,'-j1','-M','2500','-o','A00Engine.olean','-c','A00Engine.c',src.name)
    need(not msg,msg)
    leanc=bindir/('leanc.exe' if os.name=='nt' else 'leanc')
    compile_args=[] if os.name=='nt' else ['-fPIC']
    run(leanc,'-O3','-shared',*compile_args,'-o',lib,'A00Engine.c')
    pin={'engine':digest(src),'lean':banner,'c':digest(work/'A00Engine.c')}
    journal=work/'jobs.jsonl'
    records={}
    if journal.exists():
        for line in journal.read_text(encoding='ascii').splitlines():
            item=json.loads(line)
            need(item['pin']==pin,'checkpoint engine mismatch')
            records[item['i']]=item
    next_lo=82
    for i in range(55):
        mod='NJob%02d'%i
        src=ROOT/(mod+'.lean')
        obj=work/(mod+'.olean')
        lo,hi=bounds(i)
        need(lo==next_lo and lo<=hi,'interval mismatch')
        next_lo=hi+1
        meta={'i':i,'pin':pin,'lo':lo,'hi':hi,'file':digest(src)}
        if i in records:
            prev=records[i]
            need(all(prev[k]==v for k,v in meta.items()) and digest(obj)==prev['olean'],
                 'bad checkpoint '+mod)
            check_line(prev['report'],evidence(i),{native(i)})
            print(mod,lo,hi,'resumed',flush=True)
            continue
        (work/src.name).write_bytes(src.read_bytes())
        t=time.monotonic()
        log=run(lean,'-j1','-M','2400','-T','3200000','--load-dynlib='+str(lib),
                '-o',obj,src.name)
        check_line(log,evidence(i),{native(i)})
        meta.update(olean=digest(obj),report=log)
        with journal.open('a',encoding='ascii') as f:
            f.write(json.dumps(meta,sort_keys=True)+'\n')
            f.flush()
            os.fsync(f.fileno())
        print(mod,lo,hi,'OK',round(time.monotonic()-t,2),flush=True)
    need(next_lo==10726905041,'final endpoint mismatch')
    print('55 native reports OK: closed interval 82..10726905040',flush=True)
