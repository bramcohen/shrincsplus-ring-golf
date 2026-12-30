"""Rebuild small plane literals. Pass private source directory, output directory and indices."""
from pathlib import Path
import hashlib
import re
import sys

src,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
ns='Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill'
for i in sys.argv[3:]:
    raw=(src/('Uniform2754SmallPlane'+i+'.lean')).read_bytes()
    u,b,L=[(16,0,9),(16,1,8),(32,1,8),(64,1,8),(16,2,10),(16,8,9)][int(i)]
    assert f"replay {i} {L} data 0" in Path("src/Uniform2754SmallReplay"+i+".lean").read_text()
    head=f'import ShrinkSmallPlane2752\nopen {ns}\nset_option maxHeartbeats 90000000'
    def change(m):
        x,y,v=(int(s,0) for s in m.groups())
        assert x<L and y<L and v.bit_length()<=96*L*L
        for j in range(L*L):
            q=(v>>(96*j))%(1<<96)
            assert not q or q>>73
        return f'| {x}, {y} => eval% packedPlane {u} {b} {L} {x} {y}'
    text,n=re.subn(r'\| (\d+), (\d+) => (0x\w+)',change,raw.decode())
    assert n>0 and '0x' not in text
    text=text.replace('import Uniform2754SmallDense',head)
    (out/('Uniform2754SmallBuilt'+i+'.lean')).write_text(text)
    print(i,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()),n)
    if i in ('4','5'):
        audit=f'import Uniform2754ChainBinsPlane{i}\n'+text.replace('.Dense.S'+i,'.Dense.Trial'+i)
        audit+=f'''
namespace {ns}
open Uniform2754.Small.Packed
set_option maxRecDepth 32000
theorem samePlane{i} : Dense.Trial{i}.data = Dense.S{i}.data := rfl
theorem trialPlane{i} : checkedPlane {i} Dense.Trial{i}.data = true := by
  rw [samePlane{i}]
  exact plane{i}
#print axioms samePlane{i}
#print axioms trialPlane{i}
end {ns}
'''
        (out/('ShrinkSmallPlaneAudit'+i+'2752.lean')).write_text(audit)
