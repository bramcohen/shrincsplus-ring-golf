from pathlib import Path
import re,json
rates=json.loads(Path(__file__).with_name('ticks.json').read_text())
assert sum(map(sum,rates['Ticks']))==864437447
assert sum(map(sum,rates['Switch']))==870209284

lines = ['''import Uniform2754ChainPhysicalInvoiceBudget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
def ticks (j : Fin 44) (k : Fin 3) (i : Fin 28) : ℕ :=
  let row : List ℕ := match j.val*3+k.val with''']
for j in range(32,44):
 for k in range(3):
    lines.append(f'    | {j*3+k} => '+str([0,0]+rates['Ticks'][3*(j-32)+k]))
lines.append('''    | _ => []
  row[i.val]?.getD 0

theorem ticksSum : (∑ j : Fin 44, if 32 ≤ j.val then ∑ k, ∑ i, ticks j k i else 0) =
    864437447 := by decide +kernel

#print axioms ticksSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late''')
Path('Uniform2754ChainLateProofTicks.lean').write_text('\n'.join(lines)+'\n')

b=Path("Uniform2754ChainLateProof.lean").read_text()
t="\n".join(lines)+"\n"

t=re.sub(r"(?m)^(    \| (\d+) => ).*$",lambda m:m[1]+str([0,0]+rates['Switch'][int(m[2])-96]),t)
s=t.split("#print")[0].replace("import Uniform2754ChainPhysicalInvoiceBudget","import Uniform2754ChainLateProof\nimport Uniform2754ChainPhysicalInvoiceMixed")
s=s.replace("Physical.Late\n","Physical.Late.Switch\n")
s+=b[b.index("theorem bill"):].replace("Physical.Late\n","Physical.Late.Switch\n").replace("fit (X : Quote)","fit").replace("(Prices.targets X)","mixedTargets").replace("unfold Prices.targets","unfold mixedTargets")
Path("Uniform2754ChainLateProofSwitch.lean").write_text(s.replace("864437447","870209284"))
