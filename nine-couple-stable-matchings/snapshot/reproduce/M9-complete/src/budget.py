import sys
from pathlib import Path
assert __debug__
rows=[tuple(map(int,line.split()[:3])) for line in Path(sys.argv[1]).read_text().splitlines() if line.startswith('9 ')]
assert [r[1] for r in rows]==list(range(73))
need=[t for _,t,top in rows if top>=421]
assert need==[62,64,65,66,67,68,69,70,71,72]
print("Graph upper at most 420 for all other costs. Review separately",need)
