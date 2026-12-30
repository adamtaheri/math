"""Three adversarial transport fixtures, confined to build/."""
import struct,subprocess
from pathlib import Path
src=Path('forest/k62.bin').read_bytes()
off=32+struct.unpack_from('<I',src,28)[0]
assert struct.unpack_from('<II',src,off)==(4,3)
for label,w in [('early',[0]),('arity',[2,3,1,0]),('unfinished',[2,2,2])]:
    data=struct.pack('<'+'I'*len(w),*w)
    z=subprocess.check_output(['zstd','-q','-2','-c'],input=data)
    Path('build/bad-'+label).write_bytes(src[:off]+struct.pack('<III',len(w),len(w)-w.count(0),len(z))+z)
