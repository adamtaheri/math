"""Require an intact full job roster and counters. Usage: python3 ledger.py orb71.tsv orb71.err"""
from pathlib import Path
import hashlib,sys
assert __debug__
tab,log=map(Path,sys.argv[1:])
rows=sorted(tuple(map(int,t.split())) for t in tab.read_text().splitlines())
lines=[v.split() for v in log.read_text().splitlines()]
assert lines[0][:3]==['load','87455','66833']
jobs,=[int(r[1]) for r in lines if r[0]=='jobs']
assert [int(r[1]) for r in lines if r[0]=='step']==list(range(500,jobs+1,500))
assert lines[-1][0]=='complete' and len(lines[-1])==10
threshold,cost,n,vis,ok,tests,roots,best=map(int,lines[-1][1:-1])
assert n==len(rows)==jobs and n>0 and threshold in (420,421) and cost<=72
for i,(j,x,y,v,c,t,r,b) in enumerate(rows):
    assert i==j and x>=0 and 0<y<=508 and v>0 and 0<=r<=c<=v and t>=0
    assert b==0 if r==0 else threshold<=b<=420
assert [vis,ok,tests,roots]==[sum(row[i] for row in rows) for i in range(3,7)]
assert best==max(row[7] for row in rows)
if threshold==421:assert roots==0 and best==0
if threshold==420 and cost==67:assert roots>0 and best==420
digest=hashlib.sha256(''.join(' '.join(map(str,r))+'\n' for r in rows).encode()).hexdigest()
print('PASS',threshold,cost,n,vis,ok,tests,roots,best,digest)
