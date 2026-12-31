"""Independent non-Lean witness, route, and local-optimum checks."""
from pathlib import Path
from ast import literal_eval
from collections import Counter
from re import findall, search
assert __debug__
def source(n):
    return Path(n+'.lean').read_text()
edges={tuple(map(int,l.split())) for l in Path('G267.edges').read_text().splitlines()}
def edge(a,b):
    return tuple(sorted((a,b))) in edges
layers=[]
for _,ls in findall(r'def rows(\d+) : List Layer := (\[[^t]+?\])\n\ntheorem',source("Cuts")):
    layers.extend(literal_eval(ls))
assert len(layers)==267
fans=routes=0
for i,layer in enumerate(layers):
    assert len(layer)==(i if i<5 else 1)
    for j,fan in enumerate(layer):
        fans+=1
        assert len(fan)>=5
        used=set()
        for p in fan:
            routes+=1
            assert not used.intersection(p)
            used.update(p)
            route=[i]+p+([i-1-j] if i<5 else [])
            assert route[-1]<i and all(edge(a,b) for a,b in zip(route,route[1:]))
print(len(layers),'layers,',fans,'fans,',routes,'routes checked')
order=literal_eval(search(r'def order : .*? := (\[[^d]+\])\n\ndef witness',source('Lower')).group(1))
selected={x for x,y in order}
assert len(selected)==len(order)==133
for x,p in order:
    selected.remove(x)
    assert all(y==p or not edge(x,y) for y in selected)
print('133 exact peeling rows checked against literal edges')
local=literal_eval(search(r'def edges : .*? := (\[.*?\])\n',source('Disk')).group(1))
assert all(0<=u<v<23 for u,v in local)
assert len(set(local))==len(local)
nbr=[sum(1<<(u+v-i) for u,v in local if i in (u,v)) for i in range(23)]
# Insertion of vertex j creates a cycle iff it has two neighbors in one
# existing component. Traverse only acyclic prefixes. At each step there
# are exactly the two inclusion and exclusion choices unless pruned.
counts=Counter()
def grow(i,classes,S):
    counts[S.bit_count(),S>>22,(S>>1)&1,(S>>6)&1]+=1
    for j in range(i,23):
        merged=1<<j
        rest=[]
        for W in classes:
            n=(nbr[j]&W).bit_count()
            if n>=2: break
            if n==1: merged|=W
            else: rest.append(W)
        else:
            grow(j+1,rest+[merged],S|1<<j)
grow(0,[],0)
print('Forests by size, 22, 1, 6 at size at least 12',sorted((key,n) for key,n in counts.items() if key[0]>=12))
assert all(size<12 or (e and (a or b)) for size,e,a,b in counts)
print('Base optimum count',sum(n for (size,e,a,b),n in counts.items() if size==11 and not e))
for j in range(6):
    o=3+44*j
    x=j//2
    y=(x+1)%3
    r=o+6
    for base,ports in [(o,[x,y]),(o+22,[x,y,r])]:
        for u,v in local:
            if v==22:
                assert any(edge(base+u,w) for w in ports)
            else:
                assert edge(base+u,base+v)
    assert all(edge(u,v) for u,v in [(o+1,x),(o+1,y),(r,y),(o+23,x),(o+23,r),(o+28,y),(o+28,r)])
print('All 12 disk embeddings and six sets of protected incidences checked')
