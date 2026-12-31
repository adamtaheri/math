"""Construct and verify a sphere embedding from the literal edge set, using only the standard library."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from collections import Counter
import json

def verify(test,msg):
    if not test: raise ValueError(msg)

def edge(u,v):
    return tuple(sorted((u,v)))

def connected(G,V):
    seen=set(); stack=[min(V)]
    while stack:
        u=stack.pop()
        if u in seen:continue
        seen.add(u)
        stack.extend((G[u]&V)-seen)
    return seen==V

def graph6(G):
    n=len(G)
    verify(63<=n<258048,'this writer handles the medium order range')
    chars=[126,63+(n>>12),63+((n>>6)&63),63+(n&63)]
    bits=[int(i in G[j]) for j in range(n) for i in range(j)]
    bits += [0]*(-len(bits)%6)
    chars.extend(63+sum(bits[i+k]<<(5-k) for k in range(6)) for i in range(0,len(bits),6))
    result=bytes(chars)+b'\n'
    decoded=[c-63 for c in result[:-1]]
    verify(decoded[0]==63 and (decoded[1]*4096+decoded[2]*64+decoded[3])==n,'order coding')
    for i,j in combinations(range(n),2):
        offset=(j*(j-1))//2+i
        bit=(decoded[4+offset//6]>>(5-offset%6))&1
        verify(bit==(j in G[i]),'graph6 roundtrip')
    return result

def main():
    file=Path('G267.edges');V=set(range(267))
    records=[tuple(map(int,line.split())) for line in file.read_text().splitlines()]
    E=set(records)
    verify(len(E)==len(records)==795 and records==sorted(E),'edge count/duplicates/order')
    G={u:set() for u in V}
    for u,v in E:
        verify(0<=u<v<267,'simple unordered edge endpoints')
        G[u].add(v);G[v].add(u)
    verify(connected(G,V),'connected graph')
    print('edge file SHA-256',sha256(file.read_bytes()).hexdigest())
    print('degrees',dict(sorted(Counter(map(len,G.values())).items())))
    for u in V:
        verify(len(G[u])>=5 and connected(G,G[u]),'connected link with degree at least five')
    triangles={tuple(sorted((u,v,w))) for u,v in E for w in G[u]&G[v]}
    verify(len(triangles)==530 and len(V)-len(E)+len(triangles)==2,'Euler formula')
    for u,v in E: verify(len(G[u]&G[v])==2,'exactly two triangles per edge')
    # Propagate one orientation through adjacent triangles, checking each oriented edge.
    todo=[min(triangles)]; faces=[]; done=set()
    while todo:
        a,b,c=todo.pop()
        key=tuple(sorted((a,b,c)))
        if key in done:continue
        done.add(key);faces.append((a,b,c))
        for u,v,w in [(a,b,c),(b,c,a),(c,a,b)]:
            z,=(G[u]&G[v])-{w}
            todo.append((v,u,z))
    verify(done==triangles,'all triangles reached')
    arcs={};turn={u:{} for u in G}
    for a,b,c in faces:
        for u,v,w in [(a,b,c),(b,c,a),(c,a,b)]:
            verify((u,v) not in arcs and u not in turn[v],'one use of a directed edge')
            arcs[u,v]=w;turn[v][u]=w
    verify(set(arcs)=={(u,v) for u in G for v in G[u]},'all directed edges covered')
    rotation=[]
    for v in range(267):
        cycle=[min(G[v])]
        while turn[v][cycle[-1]]!=cycle[0]:
            w=turn[v][cycle[-1]];verify(w not in cycle,'simple link')
            cycle.append(w)
        verify(set(cycle)==G[v],'link is a single cycle')
        rotation.append(cycle)
    for u,v in combinations(range(267),2):
        if v in G[u]:continue
        for w,z in combinations(G[u]&G[v],2):
            verify(w in G[z],'no induced quadrangle')
    print('sphere verified',len(V),'vertices',len(E),'edges',len(faces),'triangular faces, Euler characteristic 2')
    print('every triangle facial, no induced quadrangle')
    certificate={'rotation':rotation,'oriented_faces':sorted(faces)}
    verify(json.loads(Path('G267.embedding.json').read_text())==json.loads(json.dumps(certificate)),'literal map')
    g6=graph6(G); verify(Path('G267.g6').read_bytes()==g6,'literal graph6')
    print('graph6 SHA-256',sha256(g6).hexdigest())
if __name__=='__main__':main()
