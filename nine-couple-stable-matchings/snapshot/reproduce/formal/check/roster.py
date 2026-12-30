"""Compile lossless compressed split words for exact evaluation by the Lean kernel."""
import sys,struct,subprocess
from pathlib import Path
assert __debug__
def get(k):
    b=Path(f'forest/k{k}.bin').read_bytes()
    magic,K,goal,depth,jobs,n,h,m=struct.unpack_from('<8I',b)
    assert (magic,K,goal,depth)==(0x4a394d31,k,421,15)
    data=subprocess.check_output(['zstd','-dq','--stdout'],input=b[32:32+m])
    raw=list(struct.unpack(f'<{n}I',data))
    assert raw.count(0)==jobs==n-h
    return raw

def encode(w):
    pairs=[]
    z=0
    for a in w:
        if a==0:z+=1
        else:
            assert a<=65536 and z<65536
            pairs.append(z+65536*(a-1))
            z=0
    pack=[]
    for j in range(0,len(pairs),100):
        p=pairs[j:j+100]
        v=sum(x<<(32*i) for i,x in enumerate(p))
        pack.append((len(p),v))
    out=[]
    for n,v in pack:
        for _ in range(n):
            out.extend([0]*(v%65536));out.append(1+(v//65536)%65536);v>>=32
        assert not v
    assert w==out+[0]*z
    return pack,z

print('import Shape\nnamespace Exhaust.Shape\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0')
for s in sys.argv[1:]:
    k=int(s)
    w=get(k);pairs,z=encode(w);m=w.count(0)
    print(f'def parts{k} : List (Nat × Nat) := [')
    print(',\n'.join(f'  ({n}, 0x{x:x})' for n,x in pairs)+']')
    print(f'theorem split{k} : Complete 1 (words parts{k} {z}) ∧ (words parts{k} {z}).count 0 = {m} := by')
    print('  apply split_shape; decide +kernel')
    print(f'#print axioms split{k}')
print('end Exhaust.Shape')
