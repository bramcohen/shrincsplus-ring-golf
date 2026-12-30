"""Generate two mask parents and checked slice probes. No Lean invocations."""
from hashlib import sha256
from pathlib import Path
import re
import sys

root, picks, dest = map(Path, sys.argv[1:4])
assert sha256(picks.read_bytes()).hexdigest() == '49441b1542a4f6e1318f9d1953f229f045e52fa6521541bc955800b70a74dd3e'
masks = {(int(q),int(b)):m for q,b,n,m in map(str.split,picks.read_text().splitlines())}
dest.mkdir()
prefix = 'Uniform2754PairedLow'
ns = 'Alias29.PairLite.Tape.P1.Compact'
options = '''open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
'''
manifest = []
size = count = old = 0
for q,b in [(17,10),(28,4)]:
    run = f'Run{q}B{b}'
    orig = prefix+run
    src = root/(orig+'.lean')
    s = src.read_text()
    old += src.stat().st_size
    name = ns+'.Closed'+run
    def emit(tag,imports,body):
        global size,count
        module = orig+tag+'Closed2752'
        text = ''.join('import '+u+'\n' for u in imports)
        text += f'\nnamespace {name}\n'+options+'\n'+body+f'\nend {name}\n'
        data = text.encode()
        (dest/(module+'.lean')).write_bytes(data)
        manifest.append(f'{sha256(data).hexdigest()} {module}\n')
        size += len(data)
        count += text.count('#print axioms')
        return module
    raw = re.search(r'^def source := .*\ndef raw := .*',s,re.M)[0]
    parent = emit('',re.findall(r'^import (\w+)',s,re.M)+['ShrinkMaskColumns2752'],f'''{raw}
def mask : Nat := {masks[q,b]}
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw {q}
def result := layer {q} raw offers enormous
''')
    probes = [emit('W',[parent],f'''theorem digits : coherentCheck offers = true := by decide +kernel
#print axioms digits
theorem broadOK : wideTest {q} raw enormous = true := by decide +kernel
#print axioms broadOK
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*({q}+1)) = true := by
  decide +kernel
#print axioms wideFits
''')]
    cuts = []
    for path in sorted(Path('src').glob(orig+'X[0-9].lean')):
        lo,n = map(int,re.search(r'test raw offers (\d+) (\d+) = true',path.read_text()).groups())
        assert lo==sum(k for _,k in cuts)
        cuts.append((lo,n))
        probes.append(emit('X'+str(lo),[parent],f'''theorem part{lo} : test raw offers {lo} {n} = true := by decide +kernel
#print axioms part{lo}
theorem fits{lo} : MaskColumns.fitsSlice mask raw {lo} {n} = true := by decide +kernel
#print axioms fits{lo}
'''))
    assert sum(n for _,n in cuts)==9
    cases = ''.join(f'  by_cases h{lo} : i.val < {lo+n}\n  · exact cut part{lo} _ (by omega) (by omega)\n'
                    for lo,n in cuts[:-1])
    cases += f'  exact cut part{cuts[-1][0]} _ (by omega) (by omega)\n'
    emit('Checked',probes+['ShrinkPicks2752'],f'''theorem localOK : ∀ i : Fin 9, test raw offers i.val 1 = true := by
  intro i
{cases}#print axioms localOK

theorem result_eq : result = Free2752.layerFree (retained offers) raw :=
  ShrinkPicks.uncached localOK broadOK
#print axioms result_eq
''')
    emit('Audit',[orig+'CheckedClosed2752',orig],f'''theorem agrees
    (h : ∀ i : Fin 9, test {run}.raw {run}.offers i.val 1 = true)
    (w : wideTest {q} {run}.raw {run}.enormous = true)
    (hp : retained offers = retained {run}.offers) :
    result = {run}.result :=
  ShrinkPicks.same_layer localOK broadOK h w hp
#print axioms agrees
''')
print('parents',old,'files',len(manifest),'bytes',size,'reports',count)
print(sha256(''.join(manifest).encode()).hexdigest())
