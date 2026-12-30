"""Extract the common order-six occupancy mask. Arguments are private source and output."""
import hashlib
from pathlib import Path
import re
import sys

src,out=map(Path,sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
prefix='Uniform2754PairedLowQ6'
ns='Alias29.PairLite.Tape.P1'
audit=f'''import {prefix}Half
import {prefix}Check
import Uniform2754PairedLowCacheEq
import ShrinkMaskTests2752
'''
for n in (3,6):
    raw=(src/(prefix+'M'+str(n)+'.lean')).read_bytes()
    mask=0
    rows=re.findall(r'\| (\d+),(\d+),(\d+) => (0x\w+)',raw.decode())
    assert len(rows)==480 and len(set(r[:3] for r in rows))==480
    for x,y,z,v in rows:
        x,y,z,v=map(lambda s:int(s,0),[x,y,z,v])
        assert max(x,y,z)<9 and 0<v<2**(208*18)
        for k in range(6):
            ds=[(v>>(208*(3*k+f)))%(1<<208) for f in range(3)]
            assert all(ds) or not any(ds)
            if all(ds):
                mask|=1<<(6*((9*x+y)*9+z)+k)
    assert mask.bit_count()==1211
    base=re.search(r'^def base := .*',raw.decode(),re.M)[0]
    if n==3:
        first=mask
        dep='ShrinkMaskTests2752'
        extra=f'def commonMask : Nat := {mask:#x}\n'
    else:
        assert mask==first
        dep=prefix+'S3'
        extra=''
    body=f'''namespace {ns}.Q6M{n}
set_option maxHeartbeats 155000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 450000
{extra}{base}
def cols := MaskColumns.offers Q6M3.commonMask base
def edge := lookup cols base
theorem checked : test base cols 0 9 = true :=
  MaskColumns.slice_of_fits (mask:=Q6M3.commonMask) (B:=base) (lo:=0) (n:=9) (by decide +kernel) (by decide)
#print axioms checked
end {ns}.Q6M{n}
'''
    text='import '+dep+'\n'+body
    audit+=body.replace('Q6M','TrialM')
    (out/(prefix+'S'+str(n)+'.lean')).write_text(text)
    print(n,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()))
audit+=f'''
namespace {ns}
theorem sameStageThree : TrialM3.edge = Q6M3.edge :=
  (lookupEq TrialM3.checked).trans (lookupEq Q6M3.checked).symm

theorem sameStageSix : TrialM6.edge = Q6M6.edge := by
  have b : TrialM6.base = Q6M6.base := by
    unfold TrialM6.base Q6M6.base
    rw [sameStageThree]
  exact (lookupEq TrialM6.checked).trans (b.trans (lookupEq Q6M6.checked).symm)

#print axioms sameStageThree
#print axioms sameStageSix
end {ns}
'''
(out/'ShrinkSixMaskAudit2752.lean').write_text(audit)
