"""Rebuild the proofs from source in a new directory and replay project declarations.
Run from a Mathlib v4.24.0 Lake environment with Python 3.10 or later.
No archived binaries and no preexisting project builds are read.
"""
import os, sys, re, shutil, hashlib, subprocess, tempfile
from pathlib import Path
import concurrent.futures as futures

root = Path(__file__).resolve().parent
def require(x, message):
    if not x:
        raise RuntimeError(message)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
env = os.environ.copy()
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_ABORT_ON_PANIC'] = '1'
version = subprocess.check_output(['lean','--version'],env=env,text=True).strip()
print(version, flush=True)
require('version 4.24.0,' in version, 'This release uses Lean 4.24.0')
source = root/'Lean'
files = sorted(source.glob('*.lean'))
manifest = (root/'SOURCES.sha256').read_text().splitlines()
require(manifest==[digest(p)+'  Lean/'+p.name for p in files], 'Lean source inventory or digest mismatch')
print(len(files),'Lean sources verified')
sources = {p.stem:p.read_text(encoding='utf-8') for p in files}
audits = {'Audit','DeletionAudit','Claims'} & set(sources)
mods = set(sources)-audits-{'Replay'}
imports = {m:set(re.findall(r'^import (\S+)',s,re.M)) for m,s in sources.items() if m in mods}
for m, imps in imports.items():
    require(all(k in mods or k=='Init' or k.startswith('Mathlib.') or k=='Mathlib' for k in imps),(m,imps))
    require(not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|partial)\b', sources[m]),m)
def ancestors(m):
    out = {m}
    while True:
        added = set().union(*(imports[k] & mods for k in out))-out
        if not added:
            return out
        out.update(added)
main = ancestors('ConjectureOne')
print('Equilateral dependency closure:',len(main),'modules')
def run(*args):
    p = subprocess.run(['lean','--trust=0','-DwarningAsError=true',*args],
        cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
    if p.returncode or re.search(r'PANIC|sorryAx|uncaught exception|warning:|error:',p.stdout):
        print(p.stdout, flush=True)
        raise RuntimeError(args)
    return p.stdout
def check_axioms(output):
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",output,re.M)
    for name,deps in reports:
        require(set(deps.split(', ')) <= {'propext','Classical.choice','Quot.sound'}, (name,deps))
    return {n for n,_ in reports} | set(re.findall(r"^'([^']+)' does not depend on any axioms$",output,re.M))
def build(m):
    return run(m+'.lean','-o',m+'.olean')
def replay(group):
    print('Replaying',len(group),'project modules against imported libraries')
    output = run('--run','Replay.lean',*sorted(group,reverse=True))
    print(output,flush=True)
    require(f'Kernel replay passed for {len(group)} modules,' in output,'missing replay confirmation')
with tempfile.TemporaryDirectory(prefix='triangle-kernel-') as tmp:
    out = Path(tmp).resolve()
    paths = [str(Path(k).resolve()) for k in env.get("LEAN_PATH","").split(os.pathsep) if k]
    env['LEAN_PATH'] = os.pathsep.join([str(out),*paths])
    for p in files:
        shutil.copyfile(p,out/p.name)
    print('Starting in a fresh directory, --trust=0 -DwarningAsError=true',flush=True)
    finished, started, running = set(),set(),{}
    jobs = int(env.get('JOBS','2'))
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while mods!=finished:
            ready=sorted((m for m in mods-started if (imports[m]&mods)<=finished),
                key=lambda n:(n not in main,n))
            for m in ready[:jobs-len(running)]:
                running[pool.submit(build,m)] = m
                started.add(m)
            require(running,'dependency cycle')
            batch,_=futures.wait(list(running),return_when=futures.FIRST_COMPLETED)
            for job in batch:
                m = running.pop(job)
                output=job.result()
                names = check_axioms(output)
                finished.add(m)
                print('Built',len(finished),m,'explicit axiom reports',len(names),flush=True)
    for name in sorted(audits):
        output=run(name+'.lean')
        print(output,flush=True)
        declared=set(re.findall(r'^#print axioms (\S+)\s*$',sources[name],re.M))
        found=check_axioms(output)
        require(declared and declared==found,('audit coverage',name,declared ^ found))
        print(name,len(declared),'axiom lists checked',flush=True)
    replay(main)
    if mods != main:
        replay(mods)
    print('All requested checks passed.',flush=True)

