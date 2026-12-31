from pathlib import Path
import re
from itertools import combinations
from collections import Counter
from math import comb
assert __debug__
def source(name):
    return Path(name+".lean").read_text()
edges=[tuple(map(int,row.split())) for row in Path("G267.edges").read_text().splitlines()]
assert edges==sorted(set(edges)) and len(edges)==795 and all(0<=a<b<267 for a,b in edges)
assert edges==[(int(a),int(b)) for a,b in re.findall(r'\((\d+),\s*(\d+)\)', source('Edges'))]
g6=Path("G267.g6").read_bytes()
assert g6[-1]==10 and all(63<=i<=126 for i in g6[:-1])
z=[x-63 for x in g6[:-1]]
assert z[0]==63 and ((z[1]<<12)|(z[2]<<6)|z[3])==267
bits=[t>>k&1 for t in z[4:] for k in range(5,-1,-1)]
assert comb(267,2)<=len(bits)<comb(267,2)+6 and not any(bits[comb(267,2):])
assert sorted((i,j) for j in range(267) for i in range(j) if bits[comb(j,2)+i])==edges
print('Graph6, G267.edges, Edges.lean agree exactly')
sx,sy=[int(t,16) for t in re.findall(r'def [xy] \(v : Nat\) := \(0x([\da-fA-F]+) ',source('Straight'))]
p=[tuple((z>>(31*i))&2147483647 for z in (sx,sy)) for i in range(267)]
assert len(set(p))==267
def det(a,b,c):
    x,y=p[a]; s,t=p[b]; h,k=p[c]
    return (s-x)*(k-y)-(t-y)*(h-x)
def on(a,b,c):
    return det(a,b,c)==0 and all(min(i,j)<=k<=max(i,j) for i,j,k in zip(p[a],p[b],p[c]))
cnt=Counter()
for a,b in edges:
    for c in range(267):
        if c!=a and c!=b:
            assert not on(a,b,c)
            cnt['nonincident vertex-edge']+=1
for (a,b),(c,d) in combinations(edges,2):
    if len({a,b,c,d})==3:
        e=({a,b,c,d}-{a,b}).pop()
        cnt['incident collinear' if det(a,b,e)==0 else 'incident noncollinear']+=1
    else:
        assert det(a,b,c)*det(a,b,d)>=0 or det(c,d,a)*det(c,d,b)>=0
        cnt['disjoint edges']+=1
print('Integer plane checks',dict(cnt))
print('degree distribution',dict(Counter(Counter(v for edge in edges for v in edge).values())))
