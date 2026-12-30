"""Instrument the emitter at its first failed route without changing the emitted tags."""
from pathlib import Path
p=Path("check/emit.cpp").read_text()
a="if(!fastLayer(prev,t))return;"
assert p.count(a)==1
print(p.replace(a,'''if(!fastLayer(prev,t)){cerr<<"dead "<<msteps;for(int q=0;q<msteps;q++){cerr<<" ";for(int a=0;a<steps[q].k;a++)cerr<<steps[q].port[a];}cerr<<endl;return;}'''),end='')
