"""Emit Lean graph literals for the 24 arcs. No supplied branch data."""
from pathlib import Path
import sys

lines = iter(Path(sys.argv[1]).read_text().splitlines())
print('''import Expand

/- Generated from untrusted text. N fields are id, cost, peak, gain and arity.
   The peak is not needed here. A dead row has no edges. The negative
   sentinel is read as zero. Edges retain the ordered incidence list. -/
namespace MarriageChain.Nine.Raw62
open Expand Link Semantic

def rows : List Row :=
 [''',end='')
arcs = 0
for i in range(13):
    kind, idx, cost, peak, gain, arity = next(lines).split()
    assert kind == "N" and i == int(idx)
    if int(gain)<0:
        assert int(arity)==0
    if i: print(',\n  ',end='')
    print('⟨%s,%d,['%('true' if int(cost)==62 else 'false',max(0,int(gain))),end='')
    for j in range(int(arity)):
        kind, ident, target, d, src, dst, n, pairs = next(lines).split()
        assert kind == 'E' and len(pairs)%2==0
        assert len(src)==len(dst)==8 and int(target)>i
        es = ','.join('(%s,%s)'%ab for ab in zip(pairs[::2],pairs[1::2]))
        if j: print(',',end='')
        print('\n     ⟨%d,%d,⟨[%s],[%s],%d,[%s]⟩⟩'%(int(target),int(d),','.join(src),','.join(dst),int(n),es),end='')
        arcs += 1
    print(']⟩',end='')
assert next(lines,None) is None and arcs==24
print(''']

/-- No orbit cut. The root and first layer have one and twelve children.
    Each of the twelve starts has two numerical continuations after
    two more unary steps. Neither of their routings is possible. -/
def raw : Tape :=
  ⟨graph rows,[2,13] ++ List.replicate 12 0,List.replicate 12 [2,2,3,0,0]⟩

set_option maxHeartbeats 500000000
set_option maxRecDepth 150000

theorem checked : verify raw = true := by decide +kernel

theorem exclusion :
    ¬ Exhaust.Reach (Engine.run raw.graph test) (Engine.wiring raw.graph test) Engine.root :=
  excludes raw checked

theorem bound {F : Caps.Limit} {s : Caps.Size} (sm : Caps.Small s F)
    (cover : Covers raw 62 sm) : WalkBound 62 420 := walk sm raw _ cover checked

theorem by_locations (h : Located rows 62) : WalkBound 62 420 :=
  limit (head := raw.head) (jobs := raw.jobs) h checked

#print axioms by_locations
#print axioms checked
#print axioms exclusion
#print axioms bound
end MarriageChain.Nine.Raw62''')
