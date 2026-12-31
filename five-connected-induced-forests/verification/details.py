"""Cross-check the incidental descriptions and counts in the first replay."""
from collections import Counter
from itertools import combinations,product
import json
from pathlib import Path

def check(val,why):
    if not val: raise ValueError(why)

def load(name):
    entries=[tuple(map(int,line.split())) for line in Path(name+'.edges').read_text().splitlines()]
    check(len(entries)==len(set(entries)) and all(a<b for a,b in entries),name)
    return set(entries)

H=load('H22')
R=load('R46')
B=load('B44')
E=load('G267')
V=set(range(5,27))
W=V | {v+30 for v in V}
T=W|{0,1}
X=[6,7,8,10,36,37]
Y=[5,6,11,38,40,41]
J={(11,35),(11,36),(11,41),(10,36)}
check(H|{(u+30,v+30) for u,v in H}|J==B,'private B')
check(B|{(0,v) for v in X}|{(1,v) for v in Y}==R,'full R')
D=json.loads(Path('R46.json').read_text())
check(D['vertices']==sorted(T) and D['terminals']==[0,1] and D['edges']==list(map(list,sorted(R))),'R JSON')
def rename(r,v):
    if v in (0,1): return (r//2+v)%3
    return 3+44*r+sorted(W).index(v)
E0=set()
def edge(i,j):
    E0.add(tuple(sorted((i,j))))
for r in range(6):
    for u,v in R: edge(rename(r,u),rename(r,v))
check(len(E0)==780,'block intersection')
for r in range(6):
    edge(rename((r-2)%6,38),rename(r,37))
    edge(rename((r-2)%6,37),rename(r,37))
    if r%2==0: edge(rename(r,6),rename(r+1,6))
check(E0==E,'construction does not give the final graph')

def check_faces(F,U,L):
    check(len(U)-len(L)+len(F)==2,'Euler')
    check(all(len(f)==len(set(f)) for f in F),'simple faces')
    arcs=Counter()
    turns={v:{} for v in U}
    for f in F:
        for i,u in enumerate(f):
            arcs[f[i-1],u]+=1
            turns[u][f[i-1]]=f[(i+1)%len(f)]
    check(arcs==Counter(L|{(j,i) for i,j in L}),'face arcs')
    for x,P in turns.items():
        t=min(P)
        seen=set()
        while t not in seen:
            seen.add(t)
            t=P[t]
        check(seen==set(P) and t==min(P),'link')
    seen={min(U)}
    for _ in range(len(U)): seen.update(*[set(turns[v]) for v in seen])
    check(seen==U,'connected')
check_faces(D['faces'],T,R)
check([f for f in D['faces'] if len(f)!=3]==[[0,37,38,1,6]],'pentagon')
basefaces=[f for f in D['faces'] if set(f)<=V]
check(len(basefaces)==36,'H triangles')
check_faces(basefaces+[[5,6,7,8,10,11]],V,H)
print('H, B, R and G descriptions agree exactly, including H hexagon and R pentagon')

boundary=(5,6,7,8,10,11)
nb=[sum(1<<j for j in V if tuple(sorted((i,j))) in H) for i in range(27)]
def signature(s):
    m=s
    twice=0
    parts=[]
    count=0
    while m:
        front=m&-m
        seen=0
        while front:
            w=front&-front
            front^=w
            seen|=w
            neighbors=nb[w.bit_length()-1]&s
            twice+=neighbors.bit_count()
            front|=neighbors&~seen
        m^=seen
        count+=1
        if twice>2*(s.bit_count()-count): return None
        part=tuple(v for v in boundary if (seen>>v)&1)
        if part: parts.append(part)
    check(twice==2*(s.bit_count()-count),'forest edge count')
    return tuple(sorted(parts))
def count_signatures(k):
    return Counter(signature(sum(A)) for A in combinations([1<<u for u in sorted(V)],k))
data=count_signatures(12)
check(data=={None:646646},'12-subsets')
mult=count_signatures(11)
check(sum(mult.values())==705432,'11 count')
del mult[None]
check(sum(mult.values())==3648,'11 forests')
hit=Counter()
for parts,number in mult.items():
    if all(len(part)==1 for part in parts):
        hit[tuple(v for (v,) in parts)]+=number
check(hit=={(6,8,11):20,(8,11):12,(6,8):12,(6,10):8,(7,11):8,(11,):2,(6,):2},'boundary counts')
print('12-set forests none, 11-set forests 3648, distinct boundary partitions',len(mult))
print('separated boundary forests',sum(hit.values()),sorted(hit.items()))

def components(before,after,state):
    # Each private tree component is contracted to one vertex. Keep edge multiplicities.
    nodes=list(before)+[tuple(v+30 for v in p) for p in after]
    nodes+=[(j,) for j in [0,1] if state>>j&1]
    idx={v:i for i,block in enumerate(nodes) for v in block}
    contacts=[(idx[a],idx[b]) for a,b in R-(H|{(u+30,v+30) for u,v in H}) if a in idx and b in idx]
    reach=[{j} for j in range(len(nodes))]
    for i,j in contacts:
        reach[i].add(j)
        reach[j].add(i)
    for k in range(len(nodes)):
        for C in reach:
            if k in C: C.update(reach[k])
    ncomp=len({frozenset(C) for C in reach})
    forest=len(contacts)==len(nodes)-ncomp
    joined=state==3 and idx[1] in reach[idx[0]]
    return forest,joined
counts=[0]*4
bad=0
for (A,c),(B,d),st in product(mult.items(),mult.items(),range(4)):
    forest,joined=components(A,B,st)
    if forest:
        counts[st]+=c*d
        if st==3 and not joined: bad+=c*d
check(counts==[7543216,456380,977898,12172] and bad==0,'terminal counts')
print('terminal-state forest counts',counts,'disconnected in last state',bad)
