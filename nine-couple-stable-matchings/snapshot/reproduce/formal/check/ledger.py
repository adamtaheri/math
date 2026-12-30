"""Link both semantic scans to the immutable primary ledgers, and all raw frames to the recorded outputs."""
from pathlib import Path
import sys
assert __debug__
primary,work,logs=map(Path,sys.argv[1:4])
def parse(path):
    return sorted(tuple(map(int,r.split()[:5])) for r in path.read_text().splitlines())
tot=[0]*4
for k in [62,64,65,66,67,68,69,70,71,72]:
    tag='fast' if k==72 else 'orb' if k in (70,71) else 'budget'
    original=parse(primary/'results'/f'{tag}{k}.tsv')
    n=len(original)
    assert [r[0] for r in original]==list(range(n))
    assert parse(work/f'i{k}.tsv')==original
    if (work/f'e{k}.tsv').is_file():assert parse(work/f'e{k}.tsv')==original
    v=sum(r[3] for r in original)
    m=sum(r[4] for r in original)
    lines=[x.split() for x in (logs/f'i{k}.log').read_text().splitlines()]
    assert lines[-1][:-1]==['PASS',str(k),str(n),str(v),str(m)]
    assert [int(r[1]) for r in lines if r[0]=='progress']==list(range(1000,n+1,1000))
    split,=[int(r[2]) for r in lines if r[0]=='roster' and int(r[1])==n]
    assert (logs/f's{k}.log').read_text().strip()==f'PASS shape {k} split_words {split} jobs {n} visits {v} zeros {v-m} expanded {m}'
    tot=[a+b for a,b in zip(tot,(split,n,v,m))]
    print('checked',k,split,n,v,m,v-m)
print('ALL split words, jobs, visits, expanded, blocked',*tot,tot[2]-tot[3])
assert tot[1:]==[388423,1449047724,404668695]
