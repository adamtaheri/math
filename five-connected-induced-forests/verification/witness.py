"""Check the uniform pencil-and-paper witness in the literal graph."""
from pathlib import Path
import json
if not __debug__: raise RuntimeError("run with assertions enabled")
A=[11,16,17,14,15,19,9,21,25,24,23]
B=[36,49,48,44,43,46,42,52,51,55,54]
R=json.loads(Path('R46.json').read_text())
p=lambda a,b:(min(a,b),max(a,b))
W=set(A+B)
E={p(u,v) for L in [A,B] for u,v in zip(L,L[1:])}|{(11,36)}
assert W & {6,37,38} == set()
assert len(W)==22 and len(E)==21
assert {tuple(e) for e in R['edges'] if set(e)<=W|{0,1}}==E|{(0,36),(1,11)}
F={0}; J=set()
for c in range(6):
    M={0:c//2,1:(c//2+1)%3,**{v:3+c*44+i for i,v in enumerate(R['vertices'][2:])}}
    F.update(M[v] for v in W)
    J.update(p(M[u],M[v]) for u,v in E|{(0,36),(1,11)} if M[u] in F and M[v] in F)
G={tuple(map(int,s.split())) for s in Path('G267.edges').read_text().splitlines()}
assert len(F)==133 and {e for e in G if set(e)<=F}==J and len(J)==130
assert sorted(F)==json.loads(Path('forest133.json').read_text())
print('Uniform 133-forest verified. Six induced paths and four edges to pole 0.')
