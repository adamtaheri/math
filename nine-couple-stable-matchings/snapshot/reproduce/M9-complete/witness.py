from itertools import permutations
from pathlib import Path
import re,hashlib
raw=Path('inputs/cert_n9_420.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='bcc963537789f73e3efbbe43998a8a012b1b146e19184123ffbf597a1dd85fe0'
rows=[list(map(int,r.split())) for r in re.findall(r'^  [wm]\d: ([0-8 ]+)',raw.decode(),re.M)]
assert len(rows)==18 and all(sorted(r)==list(range(9)) for r in rows)
before=[[r[:r.index(i)] for i in range(9)] for r in rows]
stable=[]
for p in permutations(range(9)):
    if not any(m in before[9+w][p.index(w)] for m,v in enumerate(p) for w in before[m][v]):
        stable.append(p)
print(len(stable),len({(i,v) for p in stable for i,v in enumerate(p)}),hashlib.sha256(b''.join(map(bytes,stable))).hexdigest())
