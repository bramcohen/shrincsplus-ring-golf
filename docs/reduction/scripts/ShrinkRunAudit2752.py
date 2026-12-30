"""Build the independent column comparisons and the original proof consumers."""
from pathlib import Path
from hashlib import sha256
import sys

out = Path(sys.argv[1])
out.mkdir()
ns = 'Alias29.PairLite.Tape.P1.Compact'
prefix = 'Uniform2754PairedLow'
manifest = []
reports = 0
for q,b in ((17,10),(28,4)):
    run = f'Run{q}B{b}'
    orig = prefix+run
    name = ns+'.Closed'+run
    parent = orig+'Closed2752'
    def put(tag,deps,body):
        global reports
        mod = orig+tag+'Closed2752'
        text = ''.join('import '+d+'\n' for d in deps)
        text += f'''
namespace {name}
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

{body}
end {name}
'''
        (out/(mod+'.lean')).write_bytes(text.encode())
        reports += text.count('#print axioms')
        manifest.append(f'{sha256(text.encode()).hexdigest()} {mod}\n')
        return mod
    rows = [put(f'Row{x}',[parent,orig,'ShrinkMaskAudit2752'], f'''theorem row{x} :
    MaskAudit.row offers {run}.offers {x} = true := by decide +kernel
#print axioms row{x}
''') for x in range(9)]
    put('Total',rows,f'''theorem offers_eq : offers = {run}.offers := by
  apply MaskAudit.total
  · exact MaskAudit.nine (fun x => MaskAudit.row offers {run}.offers x = true)
      row0 row1 row2 row3 row4 row5 row6 row7 row8
  · intro x y z h
    unfold offers MaskColumns.offers
    exact if_neg h
  · intro t y z
    rfl
  · apply MaskAudit.nine
    all_goals intro t z; rfl
  · apply MaskAudit.nine
    all_goals apply MaskAudit.nine
    all_goals intro t; rfl
#print axioms offers_eq

theorem enormous_eq : enormous = {run}.enormous := by decide +kernel
#print axioms enormous_eq

theorem result_agrees : result = {run}.result := by
  unfold result {run}.result
  rw [offers_eq, enormous_eq] <;> rfl
#print axioms result_agrees
''')
    done = prefix+f'Run{q}Done'
    text = Path('src',done+'.lean').read_text()
    body = text.split('namespace '+run+'\n')[1].split('  intro i\n')[0]
    assert body.endswith('?_ broadOK\n')
    body = body.removesuffix('?_ broadOK\n')+'localOK broadOK\n#print axioms bounded\n#print axioms below\n'
    deps = [orig+'CheckedClosed2752']
    if q == 17:
        deps += [prefix+u for u in ('CompactEq','RaisedPrice','Profile17B9OK')]
    else:
        deps.append(done)
    put('Consumer',deps,body)
print(len(manifest),reports,sha256(''.join(manifest).encode()).hexdigest())
