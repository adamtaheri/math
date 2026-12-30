"""Compare ledger summaries across the two implementations without relying on job or state numbering."""
from pathlib import Path
from collections import Counter
import sys,hashlib
assert __debug__
def load(path):
    rows=[tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    assert sorted(r[0] for r in rows)==list(range(len(rows)))
    # Prefix score, total visits, successful visits, terminal successes, attained maximum.
    return Counter((r[2],r[3],r[4],r[6],r[7]) for r in rows)
for n,key,m in [(67,"p","orb")]+[(k,"h","budget") for k in (62,64,65,66,67,68,69)]+[(70,"h","orb"),(71,"p","orb"),(72,"p","fast")]:
    a=load(Path(sys.argv[1])/'results'/f'{key}{n}.tsv')
    b=load(Path(sys.argv[2])/'results'/f'{m}{n}.tsv')
    assert a==b,(key,n,len(a-b),len(b-a))
    canonical=''.join(' '.join(map(str,row))+'\n' for row in sorted(a.elements())).encode()
    print('matched',key,n,a.total(),'jobs',len(a),'unique summaries',hashlib.sha256(canonical).hexdigest())
# Bind every ledger to its exact cost, threshold, and expected acceptance status.
def final(path,k,threshold):
    words=path.read_text().strip().splitlines()[-1].split()
    assert words[0]=='complete'
    goal,cost,count,visits,success,_,terms,maximum=map(int,words[1:-1])
    assert (goal,cost)==(threshold,k)
    if threshold==421:
        assert terms==maximum==0
    else:
        assert terms==2 and maximum==420
    first,=[line.split() for line in path.read_text().splitlines() if line.startswith('exactcut ')]
    if threshold==421:
        assert first[2]==(r1/f'c{k}.out').read_text().split()[10]
    return count,visits,success
r1=Path(sys.argv[1])/'results'
r2=Path(sys.argv[2])/'results'
assert final(r1/'p67.err',67,420)==final(r2/'orb67.err',67,420)
rows=[list(map(int,line.split()[:3])) for line in (r2/'cache.log').read_text().splitlines() if line.startswith('9 ')]
assert [v[1] for v in rows]==list(range(73))
costs=[k for _,k,x in rows if x>=421]
assert costs==[62,64,65,66,67,68,69,70,71,72]
totals=[0,0,0]
for k in costs:
    x=final(r1/f'{"h" if k<=70 else "p"}{k}.err',k,421)
    y=final(r2/f'{"budget" if k<=69 else "orb" if k<=71 else "fast"}{k}.err',k,421)
    assert x==y
    totals=[a+b for a,b in zip(totals,x)]
    cut=(r1/f'c{k}.out').read_text().split()
    assert cut[:6]==['PASS','exact',str(k),'scanned','58694139','edges,']
    assert int(cut[6])>=int(cut[10])>0 and cut[-2:]==['required','instances']
assert totals==[388423,1449047724,404668695]
print("PASS both traversals. Threshold 421, costs",costs,"jobs, visits and nonempty visits",totals,"terminal successes 0")
