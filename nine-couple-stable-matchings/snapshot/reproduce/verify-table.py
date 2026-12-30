"""Compare primary rows with the paper and the saved semantic inspector output."""
from pathlib import Path

p=Path(__file__).resolve().parent
assert __debug__
base=p/'M9-complete'
# K, stable pairs, first upper bound, jobs, visits and empty sets
expected=[
 (62,71,422,1,4,1),
 (64,73,438,58,622,245),
 (65,74,432,30,223,92),
 (66,75,456,766,37365,17914),
 (67,76,446,1317,30712,12808),
 (68,77,476,6002,1379881,784249),
 (69,78,466,12519,1774115,876888),
 (70,79,496,43356,45637663,29786912),
 (71,80,486,81234,72909118,41980403),
 (72,81,508,243140,1327278021,970919517)]
data=base/'results'
U={int(t):int(m) for n,t,m,_ in (line.split() for line in (data/'cache.log').read_text().splitlines() if line.startswith('9 '))}
assert sorted(U)==list(range(73))
assert sorted(k for k in U if U[k]>=421)==[r[0] for r in expected]
print("cost pairs upper jobs visits empty")
for k,b,u,n,v,z in expected:
    prefix='budget' if k<70 else 'orb' if k<72 else 'fast'
    rows=(data/f'{prefix}{k}.tsv').read_text().splitlines()
    a=c=t=0
    for row in rows:
        r=list(map(int,row.split()))
        a+=r[3]
        c+=r[4]
        t+=r[6]
    assert (k+9,U[k],len(rows),a,a-c,t)==(b,u,n,v,z,0)
    log=p/'formal'/'logs'/f'i{k}.log'
    done=log.read_text().splitlines()[-1].split()
    assert done[0]=='PASS' and list(map(int,done[1:-1]))==[k,n,v,v-z]
    print(k,b,u,n,v,z)
print('PASS numerical table and stored inspector summaries')
