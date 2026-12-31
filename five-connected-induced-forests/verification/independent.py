"""Read only graph data. Generate, or independently verify, integer drawing and path certificates."""
from collections import deque
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys

def check(value,why):
    if not value:
        raise ValueError(why)

N=267
V=set(range(N))
raw=Path('G267.edges').read_bytes()
edges=[tuple(map(int,s.split())) for s in raw.splitlines()]
check(len(edges)==len(set(edges))==795 and all(0<=i<j<N for i,j in edges),'literal simplicity')
adj={v:set() for v in V}
for u,v in edges:
    adj[u].add(v)
    adj[v].add(u)
print('G267.edges',sha256(raw).hexdigest())
check(min(map(len,adj.values()))>=5,'small degree')
g6=Path('G267.g6').read_bytes()
check(g6[:4]==bytes([126,63,67,74]) and g6[-1:]==b'\n','graph6 header')
check(all(63<=x<=126 for x in g6[4:-1]),'graph6 alphabet')
bits=''.join(format(x-63,'06b') for x in g6[4:-1])
pairs=[(x,y) for y in range(N) for x in range(y)]
check(len(bits)==((len(pairs)+5)//6)*6 and '1' not in bits[len(pairs):],'graph6 pad length or data')
check({p for p,v in zip(pairs,bits) if v=='1'}==set(edges),'graph6 differs')
print('graph6 agrees, 267 vertices, 795 simple edges')

# A producer of coordinates only. The checker uses no theorem about the producer.
def barycentric():
    fixed={0:(0,0),4:(1,0),5:(0,1)}
    # Sparse Gaussian elimination in a Laplacian system, with rational arithmetic.
    rows={}
    for u in sorted(V-set(fixed)):
        d={u:Fraction(len(adj[u]))}
        d.update({v:Fraction(-1) for v in adj[u]})
        rows[u]=d
    history=[]
    while rows:
        x=min(rows,key=lambda i:len(rows[i]))
        d=rows.pop(x)
        diag=d.pop(x)
        children={v:-c/diag for v,c in d.items()}
        history.append((x,children))
        for y in children:
            if y in rows:
                r=rows[y]
                k=r.pop(x)
                for v,c in children.items():
                    r[v]=r.get(v,0)+c*k
    for x,children in reversed(history):
        fixed[x]=tuple(sum(fixed[y][i]*a for y,a in children.items()) for i in (0,1))
    return [[round(t*(1<<30)) for t in fixed[v]] for v in range(N)]

def check_drawing(P):
    check(len(P)==N and all(len(p)==2 and all(type(k)==int for k in p) for p in P),'coordinates')
    check(len(set(map(tuple,P)))==N,'vertex collision')
    side={}
    for a,b in edges:
        x,y=P[a]
        dx,dy=P[b][0]-x,P[b][1]-y
        signs=[]
        for k,(s,t) in enumerate(P):
            det=dx*(t-y)-dy*(s-x)
            if det==0 and k not in (a,b):
                check((s-x)*(s-x-dx)+(t-y)*(t-y-dy)>0,('vertex on segment',a,b,k))
            signs.append((det>0)-(det<0))
        side[a,b]=signs
    cases=0
    for (a,b),(c,d) in combinations(edges,2):
        # Includes adjacent edges, with the allowed overlap at their common endpoint.
        check(side[a,b][c]*side[a,b][d]>=0 or side[c,d][a]*side[c,d][b]>=0,('crossing',a,b,c,d))
        cases+=1
    print('exact integer drawing, no vertex on an unrelated edge,',cases,'edge pairs without proper crossing')

anchors=set(range(5))
queries=[(a,b) for a,b in combinations(sorted(anchors),2) if b not in adj[a]]
queries.extend((v,-1) for v in sorted(V-anchors))

# This producer never needs a max-flow theorem. Its returned paths are checked directly.
def build_paths(a,b):
    n=2*N+1
    src=2*a+1
    sink=2*b if b>=0 else 2*N
    arcs=[set() for _ in range(n)]
    for u in V:
        arcs[2*u].add(2*u+1)
        arcs[2*u+1].update(2*v for v in adj[u])
    if b==-1:
        for v in anchors: arcs[2*v+1].add(sink)
    def bfs(net):
        prev={src:-1}
        q=deque([src])
        while q and sink not in prev:
            u=q.popleft()
            for v in sorted(net[u]):
                if v not in prev:
                    q.append(v);prev[v]=u
        check(sink in prev,('no path',a,b))
        route=[sink]
        while route[-1]!=src:
            route.append(prev[route[-1]])
        return list(reversed(route))
    residual=[set(X) for X in arcs]
    for _ in range(5):
        P=bfs(residual)
        for u,v in zip(P,P[1:]):
            residual[u].remove(v)
            residual[v].add(u)
    support=[A-R for A,R in zip(arcs,residual)]
    paths=[]
    for _ in range(5):
        Q=bfs(support)
        for u,v in zip(Q,Q[1:]): support[u].remove(v)
        paths.append([a]+[i//2 for i in Q if i<2*N and i%2==0])
    return paths

def check_paths(answers):
    check(len(answers)==len(queries),'wrong number of path families')
    for (a,b),Ps in zip(queries,answers):
        check(len(Ps)==5,'missing path')
        used=set()
        for p in Ps:
            check(len(p)==len(set(p))>=2 and p[0]==a,'not a nonempty simple path from source')
            check(all(v in adj[u] for u,v in zip(p,p[1:])),'nonedge')
            if b>=0:
                check(p[-1]==b,'target')
                required=p[1:-1]
            else:
                check(p[-1] in anchors,'terminal')
                required=p[1:]
            check(used.isdisjoint(required),'path collision')
            used.update(required)
    print(len(queries)-(N-5),'nonadjacent anchor pairs and',N-5,'other sources certified by',len(queries)*5,'paths')

def check_lower():
    # Two repeated 22-subsets, with offsets from the first label in each block.
    A=[0,4,5,6,11,12,13,14,18,20,21,26,27,28,31,32,33,34,36,40,42,43]
    B=[2,4,5,8,10,11,13,15,18,20,21,22,23,27,29,33,34,35,36,39,42,43]
    U={0}|{3+44*r+i for r in range(6) for i in (A if r<4 else B)}
    check(len(U)==133 and U<=V,'lower cardinality')
    count=0
    while U:
        leaves={v for v in U if len(adj[v]&U)<2}
        check(leaves,'lower witness cycle')
        U-=leaves
        count+=1
    print('133-set peeled to empty in',count,'rounds')

def main():
    file=Path('drawing_and_paths.json')
    if '--generate' in sys.argv:
        P=barycentric()
        check_drawing(P)
        routes=[build_paths(a,b) for a,b in queries]
        check_paths(routes)
        file.write_text(json.dumps([P,routes],separators=(',',':'))+'\n')
    P,Ps=json.loads(file.read_text())
    check_drawing(P)
    check_paths(Ps)
    check_lower()

if __name__=='__main__': main()
