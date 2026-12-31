"""Reconstruct H, R, G from the hand proof. Run with python3 construct.py PATH_TO_CLEAN."""
import hashlib
import itertools
import json
from pathlib import Path
import sys
assert __debug__, "Assertions required"
folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path('.')

def edge(x,y):
    assert x != y
    return tuple(sorted((x,y)))

def path(vertices):
    return {edge(x,y) for x,y in zip(vertices,vertices[1:])}

def cycle(vertices):
    return path(vertices+[vertices[0]])

def dom(E):
    return {v for e in E for v in e}

def sub(E,p):
    return {e for e in E if set(e) <= set(p)}

def rename(E,f):
    return {edge(f(x),f(y)) for x,y in E}

def neighbors(E,v):
    return {u if v==w else w for u,w in E if v==u or v==w}

def disk(r,t,c):
    assert len(r)==len(t)==5
    assert len(set(r+t+[c]))==11
    return cycle(r) | cycle(t) | {edge(t[i],u) for i in range(5) for u in [c,r[i],r[(i+1)%5]]}

def strip(A,B,p,q,route):
    assert not dom(A) & dom(B)
    assert sub(A,p)==path(p) and sub(B,q)==path(q)
    assert route[0]==(p[0],q[0]) and route[-1]==(p[-1],q[-1])
    for (u,v),(w,x) in zip(route,route[1:]):
        assert (p.index(w)-p.index(u),q.index(x)-q.index(v)) in [(1,0),(0,1)]
    cross = {edge(u,v) for u,v in route}
    for a,b,E in [(p,q,B),(q,p,A)]:
        for u in a:
            adj = [v for v in b if edge(u,v) in cross]
            assert 1<=len(adj)<=3
            if len(adj)==3:
                assert neighbors(E,adj[0]) & neighbors(E,adj[2])=={adj[1]}
    return A|B|cross

def witness(E,p,extra,closed=False):
    p_edges = cycle(p) if closed else path(p)
    assert sub(E,p)==p_edges
    other = {v:neighbors(E,v)&set(p) for v in dom(E)-set(p)}
    assert {v:U for v,U in other.items() if len(U)>1}=={v:{p[i],p[(i+1)%len(p)]} for i,v in enumerate(extra)}
    assert len(extra)==len(p_edges)

def check_file(name,E):
    raw = (folder/name).read_bytes()
    lines = [tuple(map(int,row.split())) for row in raw.decode().splitlines()]
    assert lines==sorted(E)
    print(name,len(dom(E)),len(E),hashlib.sha256(raw).hexdigest())

L=disk([6,19,20,16,11],[15,18,17,13,5],14)
assert neighbors(L,6)&neighbors(L,11)=={5}
L.remove((6,11))
D=disk([7,9,12,10,8],[21,22,23,24,25],26)
H=strip(L,D,[6,19,20,16,11],[7,9,12,10],[(6,7),(6,9),(19,9),(20,9),(20,12),(16,12),(11,12),(11,10)])
check_file("H22.edges",H)
B=strip(H,rename(H,lambda x:x+30),[10,11],[36,35,41],[(10,36),(11,36),(11,35),(11,41)])
R=B.copy()
for v,p,extra in [(0,[6,7,8,10,36,37],[9,25,24,11,39]), (1,[6,5,11,41,40,38],[15,13,35,42,54])]:
    witness(R,p,extra)
    R.update(edge(v,w) for w in p)
boundary=[0,37,38,1,6]
witness(R,boundary,[36,55,40,5,7],closed=True)
raw=(folder/"R46.json").read_bytes()
J=json.loads(raw)
assert J['vertices']==sorted(dom(R)) and J['terminals']==[0,1]
assert [tuple(e) for e in J['edges']]==sorted(R)
assert len(J['faces'])==86
assert J['faces'][0]==boundary
assert sorted(tuple(sorted(t)) for t in J['faces'][1:])==[t for t in itertools.combinations(sorted(dom(R)),3) if len(sub(R,t))==3]
print("R46.json",len(dom(R)),len(R),hashlib.sha256(raw).hexdigest())
private=sorted(dom(B))
def lab(i,j,v):
    if v==0: return i%3
    if v==1: return (i+1)%3
    return 3+44*(2*(i%3)+j)+private.index(v)

skeleton=set()
disks=[]
for i in range(3):
    skeleton.add(edge(lab(i,0,6),lab(i,1,6)))
    for j in range(2):
        f=lambda v:lab(i,j,v)
        pentagon=[f(v) for v in boundary]
        skeleton |= cycle(pentagon)
        skeleton.add(edge(lab(i-1,j,38),f(37)))
        skeleton.add(edge(lab(i+1,j,37),f(37)))
        disks.append((pentagon,rename(R,f)))
assert len(dom(skeleton))==21 and len(skeleton)==45
G=skeleton.copy()
for p,E in disks:
    assert dom(G)&dom(E)==set(p)
    assert sub(G,p)==cycle(p)==sub(E,p)
    G |= E
assert dom(G)==set(range(267)) and len(G)==795
check_file("G267.edges",G)

# Independent explicit check of short-cycle claims in the constructed graph.
# A chordless C4 exists iff a nonedge has two nonadjacent common neighbors.
def test(E,triangles):
    N={v:neighbors(E,v) for v in dom(E)}
    cnt=0
    for u,v in itertools.combinations(sorted(dom(E)),2):
        common=N[u]&N[v]
        if edge(u,v) in E:
            cnt+=len(common)
        else:
            assert all(edge(x,y) in E for x,y in itertools.combinations(common,2))
    assert cnt==3*triangles
for E,t in [(L,14),(D,15),(H,36),(B,75),(R,85),(skeleton,20),(G,530)]:
    test(E,t)
print("Generated edge lists agree. Strip, fan, pentagon, triangle and induced-square checks passed.")

W=[5,15,18,17,16,12,9,21,26,24,8]
assert sub(H,W)==path(W)
selected={0}
arms=set()
for i in range(3):
    for j in range(2):
        for d in [0,30]:
            P=[lab(i,j,w+d) for w in W]
            assert not selected.intersection(P)
            selected.update(P)
            arms.update(path(P))
            assert len(neighbors(G,0).intersection(P))<=1
assert len(selected)==133 and sub(G,selected-{0})==arms
print("Twelve induced 11-paths with one pole give a 133-vertex forest.")
