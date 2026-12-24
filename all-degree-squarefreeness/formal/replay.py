"""Paper eight: replay the exact source units. No network access required."""
import argparse
from contextlib import nullcontext
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
import time
import zipfile

import jobs
from jobs import need, digest

ROOT=Path(__file__).resolve().parent
MATHLIB='85e3a25e006c35636f0e53b0e9296caca2685bc0'
LIBS='mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible'.split()
INDEX='ca80a8cd74ab2a7c5ea299c3c1d95430639adf4b0e6b09b8383335036b665d94'
SOURCE='bb89ec288f517b44bde39d8bb423e70b396471f2e49726950b4ccbd0ddd817d4'
CORE='A00Engine A01Trial A02Mark A03Table B01Scan B02Block C01Early C02Trail D01Endpoint D01Windows D02Audit'.split()
JOB=['NJob%02d'%i for i in range(55)]
FINAL=['Z01Assembly','Z02Audit']
MODULES=CORE+JOB+FINAL


def verify(packet):
    base=ROOT.parent
    names=set()
    for row in (base/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        sha,name=row.split('  ',1)
        need(re.fullmatch(r'(?:formal/)?[A-Za-z0-9][A-Za-z0-9_.-]*',name)
             and name not in names,'unexpected path')
        need(not (base/name).is_symlink() and digest(base/name)==sha,'mismatch '+name)
        names.add(name)
    expected={'formal/'+p.name for p in ROOT.iterdir() if p.is_file()}
    expected.update({'README.md','PROVENANCE.md','paper-eight.pdf','paper-eight.tex'})
    need(names==expected,'manifest mismatch '+str(names^expected))
    if packet:
        with zipfile.ZipFile(packet) as z:
            need(sorted(z.namelist())==sorted(names|{'SHA256SUMS'}),'packet file list')
            for name in z.namelist():
                need(z.read(name)==(base/name).read_bytes(),'archive mismatch '+name)
    print(len(names),'payload hashes OK',flush=True)


def imports(data):
    return re.findall(r"^import (\S+)", data.decode("utf-8"), re.M)


def audit(log, names):
    lines = log.splitlines()
    need(len(lines) == len(names), "unexpected output: "+log[:1600])
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for n, line in zip(names, lines):
        if line == "'"+n+"' does not depend on any axioms":
            continue
        found = re.fullmatch("'"+re.escape(n)+r"' depends on axioms: \[([^\]]+)\]", line)
        need(found and set(found.group(1).split(", ")) <= allowed, "unexpected: "+line)


def parent_reports(log, data):
    # The published Q1 files also print multiline #check statements.
    need(not re.search(r"(warning:|error:|sorryAx)", log), log[:1600])
    short = re.findall(r"^#print axioms (\S+)$", data.decode("utf8"), re.M)
    lines = [s for s in log.splitlines() if s.startswith("'") and "axioms" in s]
    full = [s.split("'")[1] for s in lines]
    need(len(short) == len(full) and all(a == b or a.endswith("."+b)
         for a, b in zip(full, short)), "parent reports mismatch: "+repr((short,full)))
    audit("\n".join(lines), full)


def job_text(i):
    test='early' if i==0 else ('ticket true '+str(i-1) if i<6 else 'ticket false '+str(i-6))
    return ('import A00Engine\n\nnamespace CubicHeat.Sieve\n\ntheorem evidence%02d : '%i+
            test+' = true := by native_decide\n\nend CubicHeat.Sieve\n\n#print axioms '+jobs.evidence(i))


def reports(data):
    return re.findall(r'^#print axioms (\S+)$',data.decode('utf8'),re.M)


def validate():
    index=ROOT/'units.txt'
    need(digest(index)==INDEX,'unit index')
    rows=[s.split() for s in index.read_text(encoding='ascii').splitlines()]
    order=[r[0] for r in rows]
    need(len(set(order))==len(rows)==125 and sum(len(r)-1 for r in rows)==391,'unit count')
    need(order[-len(MODULES):]==MODULES,'decision plan')
    need({p.stem for p in ROOT.glob('*.lean')}==set(order),'unexpected Lean files')
    src={m:(ROOT/(m+'.lean')).read_bytes() for m in order}
    need(hashlib.sha256(b''.join(src.values())).hexdigest()==SOURCE,'Lean source pin')
    known={'Init'}
    for m,data in src.items():
        for dep in imports(data):
            need(dep.startswith('Mathlib.') or dep in known,m+' missing dependency '+dep)
        known.add(m)
        if m in JOB:
            need(data.decode().rstrip()==job_text(JOB.index(m)),'native decision '+m)
        else:
            need(not re.search(rb'\b(axiom|sorry|admit|unsafe|native_decide|implemented_by|run_tac|opaque|extern)\b',data),'unexpected token '+m)
    need(set(imports(src['Z01Assembly']))==set(JOB)|{'D01Windows'},'missing evidence')
    need(sum(len(reports(data)) for data in src.values())==696,'report count')
    lo=82
    for i in range(55):
        start,stop=jobs.bounds(i)
        need(start==lo and start<=stop,'job boundary')
        lo=stop+1
    need(lo==10726905041,'endpoint')
    return src


def audit_final(log,final):
    lines=re.split(r"\n(?=')",log.strip())
    need(len(lines)==len(final)==7,'unexpected final output: '+log[:700])
    for n,line,idx in zip(final,lines,[range(1,6),range(6,55),range(1,55)]+[range(55)]*4):
        jobs.check_line(line,n,{jobs.native(i) for i in idx})


def make_run(work,deps,deadline):
    flags=sp.BELOW_NORMAL_PRIORITY_CLASS|sp.CREATE_NO_WINDOW if os.name=='nt' else 0
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[work,*deps])))
    def run(*cmd,timeout=600):
        left=int(deadline-time.monotonic())
        need(left>0,'replay time limit')
        out=sp.run(cmd,cwd=work,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True,
                   encoding='utf8',creationflags=flags,timeout=min(left,timeout))
        need(out.returncode==0,out.stdout[:4200] or str(out.returncode))
        return out.stdout.strip()
    return run


def build(src,modules,work,lean,run):
    for m in modules:
        data=src[m]
        name=m+'.lean'
        (work/name).write_bytes(data)
        cap='4400' if m in list(src)[:11] else '4700'
        log=run(lean,'-j1','-M',cap,'-T','3200000','-o',m+'.olean',name)
        if m=='Z02Audit':
            audit_final(log,reports(data))
        elif m in ('Discriminant','Persist','Q1'):
            parent_reports(log,data)
        else:
            audit(log,reports(data))
        print(m,'OK',flush=True)


def compile_all(args,src):
    lean=shutil.which(args.lean)
    need(lean,'Lean executable not found')
    lean=Path(lean).absolute()
    packs=args.packages.resolve()
    deps=[packs/x/'.lake/build/lib/lean' for x in LIBS]
    need(all(x.is_dir() for x in deps),'missing prebuilt dependencies')
    deadline=time.monotonic()+10800
    with tempfile.TemporaryDirectory(prefix='paper-eight-') as tmp:
        work=Path(tmp)
        run=make_run(work,deps,deadline)
        banner=run(lean,'--version')
        need('version 4.34.0-rc2,' in banner and jobs.LEAN in banner,banner)
        need(run('git','-C',str(packs/'mathlib'),'rev-parse','HEAD')==MATHLIB,'Mathlib HEAD')
        build(src,list(src)[:68],work,lean,run)
        print('68 units, 634 standard axiom reports. Conditional proof OK.',flush=True)
        if args.proof_only:
            return
        if args.checkpoint:
            cache=args.checkpoint.resolve()
            cache.mkdir(exist_ok=True)
            need(not any(cache.iterdir()) or (cache/'jobs.jsonl').is_file(),
                 'use only an empty directory or your own trusted checkpoint')
            mgr=nullcontext(cache)
        else:
            mgr=tempfile.TemporaryDirectory(prefix='paper-eight-native-')
        with mgr as cache:
            cache=Path(cache)
            jobs.compute(cache,lean,deadline)
            need(digest(cache/'A00Engine.olean')==digest(work/'A00Engine.olean'),'engine mismatch')
            # No native library loaded when checking the assembly.
            final_run=make_run(work,[cache,*deps],deadline)
            build(src,FINAL,work,lean,final_run)
    print('PASS: all degrees. Seven final reports, exactly 55 native decisions for the full theorem.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--packages',type=Path)
    parser.add_argument('--packet',type=Path)
    parser.add_argument('--check-only',action='store_true')
    parser.add_argument('--proof-only',action='store_true')
    parser.add_argument('--checkpoint',type=Path,help='opt-in trusted local native job cache; omit for clean replay')
    args=parser.parse_args()
    verify(args.packet)
    src=validate()
    print('125 units, import order, 55 job statements and 696 audit directives OK.',flush=True)
    if args.check_only:
        print('No Lean rebuild or computation in check-only mode.')
        return
    need(args.packages is not None,'--packages required')
    compile_all(args,src)


if __name__=='__main__':
    main()
