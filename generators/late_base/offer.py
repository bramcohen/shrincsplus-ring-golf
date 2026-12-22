"""Generate the late-cost target with one shared residual allowance."""
from pathlib import Path
from decimal import Decimal as D, ROUND_CEILING
import csv
pre='Uniform2754ChainPrefixProof'
data=list(csv.DictReader(open('Uniform2754ChainOrderedProofNativeAfter4.csv')))
prices={(int(r['n']),int(r['width'])):int(r['ticks']) for r in data}
assert len(prices)==78
for r in data:
    assert int(r['ticks'])==int((D(r['after'])*2**20).to_integral_value(rounding=ROUND_CEILING))
assert [prices[3,u] for u in [16,32,64]]==[78,6,1]
assert sum(prices.values())==654436142
for q,caps in [(4,[745299,39544,320]),(5,[3870819,596996,8515]),(6,[8189112,2774833,109062])]:
    for u,cap in zip((16,32,64),caps):
        prices[q,u]=cap
base=Path(pre+'DetailedOffer.lean').read_text()
s=base[:base.index('    | 0 =>')].replace('detailedOffer','pooledFourOffer')
for j,u in enumerate((16,32,64)):
    s+=f'    | {j} => {[0,0]+[prices[q,u] for q in range(3,29)]}\n'
amount=sum(prices.values())
s+='''    | _ => []
  v[i.val]?.getD 0

theorem totalPooledFour : (∑ k, ∑ i, pooledFourOffer k i) = '''+str(amount)+''' := by decide +kernel
#print axioms totalPooledFour
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
'''
f=Path(pre+'PooledFourOffer.lean')
assert not f.exists() or f.read_text()==s
if not f.exists():f.write_text(s)
print(amount)
