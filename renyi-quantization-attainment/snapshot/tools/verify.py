"""Read fresh .olean files directly for kernel replay, then query public #print axioms.
Run with just Lean 4.24 and the pinned Mathlib dependencies externally provisioned.
Usage: python3 verify.py WORK OBJECTS DIR1 DIR2... -- ROOT1 ROOT2 ... -- TARGET1 TARGET2 ...
WORK must be a new directory. OBJECTS must contain only the new compilation artifacts.
"""
from pathlib import Path
import os, sys, subprocess as sp, hashlib

def check(cond, msg):
    if not cond:
        raise SystemExit(msg)
args=sys.argv[1:]
work,out=map(lambda s:Path(s).resolve(),args[:2])
sources = [x.resolve() for s in args[2:args.index('--')] for x in Path(s).glob('*.lean')]
args=args[args.index('--')+1:]
roots=args[:args.index('--')]
targets=args[args.index('--')+1:]
files={p.stem:p for p in sources}
check(len(files)==len(sources), 'duplicate source filename')
work.mkdir(exist_ok=False)
seen=set()
ext=set()
pub=set()
def visit(m):
    if m in seen: return
    if m.startswith("Mathlib."):
        ext.add(m)
        return
    seen.add(m)
    stack=[]
    for line in files[m].read_text().splitlines():
        if line.startswith('import '):
            for dep in line[7:].split():
                visit(dep)
        if line.startswith(('namespace ','section ')): stack.append((line.split()[0],line.split()[1]))
        if line.startswith('end '): check(line.split()[1]==stack.pop()[1],'namespace mismatch')
        if line.startswith(('theorem ','lemma ')):
            n='.'.join([s for t,s in stack if t=='namespace']+[line.split()[1]])
            check(n not in pub,'duplicate theorem '+n)
            pub.add(n)
    check(not stack,'unclosed namespace')
for m in roots: visit(m)
check(seen==set(files),f'unaccounted sources {set(files)-seen}')
check(all((out/(n+'.olean')).exists() for n in seen),'missing object file')
check(targets and set(targets)<=pub,'missing targets')
digests=''.join(f'{hashlib.sha256(files[n].read_bytes()).hexdigest()}  {n}.lean\n' for n in sorted(seen))
(work/'sources.sha256').write_text(digests)
(work/'external.txt').write_text(''.join(m+'\n' for m in sorted(ext)))
(work/'locals.txt').write_text(''.join(m+'\n' for m in sorted(seen)))
print('Source closure SHA-256',hashlib.sha256(digests.encode()).hexdigest(),flush=True)
env=dict(os.environ,LEAN_ABORT_ON_PANIC='1')
def run(cmd,log):
    p=sp.run(cmd,cwd=work,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    (work/log).write_text(p.stdout)
    if p.returncode or 'PANIC' in p.stdout or 'sorryAx' in p.stdout:
        print(p.stdout)
        raise SystemExit(f'failed {cmd}')
    return p.stdout
print(run(['lean','--version'],'lean.log').strip(),flush=True)
result=run(['lean','-DwarningAsError=true','--run',str(Path(__file__).resolve().parent/'Kernel.lean'),str(out),'external.txt','locals.txt',*targets],'kernel.log')
print(result,flush=True)
check(result.endswith('LOCAL KERNEL REPLAY PASSED\n'),'incomplete replay')
env['LEAN_PATH']=str(out)+os.pathsep+env.get('LEAN_PATH','')
header=''.join('import '+m+'\n' for m in roots)
(work/'Public.lean').write_text(header+''.join('#print axioms '+n+'\n' for n in sorted(pub)))
result=run(['lean','-DwarningAsError=true','Public.lean'],'axioms.log')
rows=result.splitlines()
check(len(rows)==len(pub), 'unexpected axiom row count')
for n,r in zip(sorted(pub),rows):
    if r=="'"+n+"' does not depend on any axioms": continue
    prefix="'"+n+"' depends on axioms: ["
    check(r.startswith(prefix) and r.endswith(']'),r)
    check(set(r[len(prefix):-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'},r)
print('Public theorem and lemma axiom checks passed',len(pub),flush=True)
(work/'Targets.lean').write_text(header+''.join('#check '+n+'\n' for n in targets))
print(run(['lean','-DwarningAsError=true','Targets.lean'],'targets.log'))
