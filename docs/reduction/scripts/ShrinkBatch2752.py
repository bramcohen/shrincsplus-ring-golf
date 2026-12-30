"""Write compact cap-nine probes into a new directory. See Shrink2752.md."""
from pathlib import Path
from hashlib import sha256
import re
import sys

src = Path('src')
prefix = 'Uniform2752FinalPProductCell'
dest = Path(sys.argv[1])
dest.mkdir()
manifest = []
total = 0
old = 0
cells = 0

def write(name, body):
    global total
    body = '\n'.join(line.rstrip() for line in body.strip().splitlines()) + '\n'
    text = body.encode()
    with (dest/(name+'.lean')).open('xb') as out:
        out.write(text)
    total += len(text)
    manifest.append(f'{sha256(text).hexdigest()}  {name}.lean\n')

def slices(n,w):
    return f'''by
    refine by_slices {n} {w} (by decide) ?_
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel'''

for defs in sorted(src.glob(prefix+'*Defs.lean')):
    hit = re.fullmatch(prefix+r'(\d+)_(\d+)Defs',defs.stem)
    if not hit:
        continue
    q,u = map(int,hit.groups())
    if q < 9:
        continue
    key = f'{q}_{u}'
    if len(sys.argv)>2 and key not in sys.argv[2:]:
        continue
    cells += 1
    base = prefix+key
    out = base+'Batch2752'
    ns = 'Uniform2754.ChainDetailed.Product.Cell'+key
    old += sum(f.stat().st_size for f in src.glob(base+'*.lean')
               if re.fullmatch(base+r'(Step[A-G][12]?[ab]?|Data)',f.stem))
    header = f"""
/-! Compact joint certificates, ShrinkBatch2752.py. -/
namespace {ns}.BatchProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank (sharedEBank)
set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
"""
    end = f'end {ns}.BatchProbe'
    write(out+'Defs',f'''import {base}Defs
import ShrinkBatch2752
{header}
def config : Batch :=
  ⟨{q}, {u}, shiftMask3Val, rad{key}, quota{key}, bankAt{key}⟩
{end}''')
    steps = {}
    for file in sorted(src.glob(base+'Step*.lean')):
        if re.fullmatch(base+r'Step[A-F][12]?[ab]?',file.stem):
            for idx,ty in re.findall(r'^theorem step_block_(\d+) : (.*?) :=',file.read_text(),re.M):
                assert int(idx) not in steps
                steps[int(idx)] = ty
    assert set(steps) == set(range(11)), (base,steps.keys())
    for j in range(11):
        three = j == 3
        im = f'import {out}J4\nimport ShrinkBatchThree2752' if three else f'import {out}Defs'
        candidate = 'candidate3' if three else f'candidate {j}'
        call = 'finish3 t (by decide) valid4' if three else f'finish {j} t (by decide) (by decide) (by decide)'
        test = 'test3' if three else f'test {j}'
        write(out+f'J{j}',f'''{im}
{header}
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def t : PairBank := eval% config.{candidate}

private theorem audit_ok : checkRange 0 {256 if three else 64} (config.{test} t) = true := {slices(256,4) if three else slices(64,1)}

private theorem rows_ok : checkRange 0 2002 (config.row {j} t) = true := {slices(2002,32 if three else 64)}

theorem valid{j} : config.Valid {j} :=
  config.{call} (by decide +kernel) audit_ok rows_ok

theorem step_block_{j} : {steps[j]} :=
  valid{j}.2

#print axioms step_block_{j}
#print axioms audit_ok
#print axioms rows_ok
#print axioms valid{j}
{end}''')
    g = (src/(base+'StepG.lean')).read_text()
    fee = g[g.index('private theorem natBank_unfold5'):g.index('private abbrev PW0')]
    wf = g[g.index('theorem wf_ok_all'):g.index('private abbrev PG')]
    wf = re.sub(r'exact wf_ok_(\d+)\b',lambda m: f'exact valid{m[1]}.1' if int(m[1]) < 11 else m[0],wf)
    imports = '\n'.join(f'import {out}J{j}' for j in range(11))
    aks = '\n'.join('#print axioms '+n for n in re.findall(r'^(?:private )?theorem (\w+)',fee,re.M))
    write(out+'G',f'''import ShrinkStepRange2752
import Uniform2752FinalPProductGBankQ{q}A
import Uniform2752FinalPProductGBankQ{q}B
{imports}
{header}
open Uniform2754.ChainDetailed.Product.GBankQ{q}

{fee}
{aks}
private theorem wf_ok_11 : checkRange 0 2002 (checkWellFormedAt {q} stateBankCell 11 bank11_{key}) = true :=
  unpackRange {q} stateBankCell 11 bank11_{key} 2002 $ {slices(2002,100)}

{wf}
theorem guard_ok : checkRange 0 2002 (checkGuardAt {q} stateBankCell gBankQ{q} bank11_{key}) = true :=
  GuardSchedule.guardsNine {q} stateBankCell gBankQ{q} bank11_{key} $ {slices(2002,32)}

#print axioms wf_ok_11
#print axioms wf_ok_all
#print axioms guard_ok
{end}''')
    d = (src/(base+'Data.lean')).read_text()
    d = d[d.index('set_option autoImplicit'):].replace(ns+'\n',ns+'.BatchProbe\n')
    d = d.replace('#print axioms step_ok_all',f'#print axioms receipt0_{key}\n#print axioms step_ok_all')
    write(out+"Data",
          f'import {out}G\nimport Uniform2752FinalPProductEBank\n\n'+
          d)
assert cells
digest = ''.join(sorted(manifest)).encode()
(dest/'SHA256SUMS').write_bytes(digest)
print(cells,'cells',len(manifest),'modules',old,'old bytes',total,'new bytes')
print(sha256(digest).hexdigest(),' SHA256SUMS')
