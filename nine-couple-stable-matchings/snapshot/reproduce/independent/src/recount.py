"""Recount the public example from women's assignments. Compare the full stable set."""
import hashlib,itertools,pathlib,sys
assert __debug__
root=pathlib.Path(sys.argv[1])
raw=(root/'inputs/cert_n9_420.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bcc963537789f73e3efbbe43998a8a012b1b146e19184123ffbf597a1dd85fe0'
L={}
U=range(9)
for line in raw.decode('ascii').splitlines():
    if not line.startswith('  '):continue
    who,prefs=line.strip().split(':')
    assert who not in L
    L[who]=tuple(map(int,prefs.split()))
    assert sorted(L[who])==list(U)
assert len(L)==18
men=[[L[f'm{m}'].index(w) for w in U] for m in U]
women=[L[f'w{w}'] for w in U]
def valid(husband):
    threshold=[None]*9
    for w,m in enumerate(husband):threshold[m]=men[m][w]
    for w,row in enumerate(women):
        for m in row:
            if husband[w]==m:break
            if men[m][w]<threshold[m]:return False
    return True
good=[]
for j,h in enumerate(itertools.permutations(U),1):
    if valid(h):good.append(bytes(h.index(m) for m in U))
used={(i,w) for a in good for i,w in enumerate(a)}
assert j==362880 and len(good)==len(set(good))==420 and len(used)==76
print(len(good),len(used),hashlib.sha256(b''.join(sorted(good))).hexdigest())
