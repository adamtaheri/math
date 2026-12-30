from pathlib import Path
import sys
n=0
print('import Alloc\nnamespace Alloc\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000')
print('def marg (l : List Nat) : Margin := fun i => l[i.val]?.getD 0')
print('def claim (e : List Edge) (u v : List Nat) (rows : List (List Nat)) : Prop := ∀ a : List Entry, a ∈ rows.map (e.zip ·) ↔ Fits e (marg u) (marg v) a')
def vec(x):return '['+','.join(x)+']'
for i,l in enumerate(Path(sys.argv[1]).read_text().splitlines()):
    u,v,es,*decl=l.split()
    if len(decl)==1: continue
    e=vec([f'({r},{s})' for r,s in zip(es[::2],es[1::2])])
    print(f'theorem key{i} : claim {e} {vec(u)} {vec(v)} {vec(list(map(vec,decl)))} := by')
    print('  unfold claim; apply checked; decide +kernel')
    print(f'#print axioms key{i}')
    n+=1
assert n==330
print('end Alloc')
