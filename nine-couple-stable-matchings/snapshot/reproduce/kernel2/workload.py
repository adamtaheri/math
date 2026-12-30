"""Check scale figures against the primary job ledger."""
from collections import Counter
from pathlib import Path
import sys

rows = [tuple(map(int,x.split())) for x in Path(sys.argv[1]).read_text().splitlines()]
assert sorted(r[0] for r in rows)==list(range(243140))
freq = Counter((x[1],x[2]) for x in rows)
single = [x for x in rows if freq[x[1],x[2]]==1]
for name, block in (("all", rows),("singleton", single)):
    print(name,len(block),"jobs",sum(x[3] for x in block),"visits",sum(x[3]-x[4] for x in block),"blocked")
print("distinct vertex-score pairs",len(freq))
biggest=max(rows,key=lambda x:x[3])
print("largest job",biggest[0],"visits",biggest[3],"blocked",biggest[3]-biggest[4])
