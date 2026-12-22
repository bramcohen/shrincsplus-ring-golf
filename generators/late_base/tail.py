"""Compare the two late schedules with identical early overrides."""
import csv,re
from pathlib import Path
base="Uniform2754ChainPrefixProofPooledFourOffer"
src=Path(base+'.lean').read_text()
prices=[list(map(int,s.split(','))) for s in re.findall(r'=> \[([0-9, ]+)\]',src)]
assert len(prices)==3 and all(len(z)==28 for z in prices)
assert sum(map(sum,prices))==670571973
orig=[list(z) for z in prices]
seen=set()
for row in csv.DictReader(open('Uniform2753TailWidths.csv')):
    i=[16,32,64].index(int(row['width']))
    j=int(row['n'])-1
    assert (i,j) not in seen and prices[i][j]==int(row['forecast_ticks'])
    seen.add((i,j))
    if j>=19:prices[i][j]=int(row['ticks'])
assert seen=={(i,j) for i in range(3) for j in range(8,28)}
changes=[sum(p[j]-o[j] for p,o in zip(prices,orig)) for j in range(28)]
assert changes[2:]==[int(r['delta_ticks']) for r in csv.DictReader(open('Uniform2754ChainOrderedProofNativeTail3From20.csv'))]
total=sum(map(sum,prices))
left=870209284-total
assert total==709744959 and left==160464325
print(total,left,left/2**20,sum(changes)/2**20)
s=src[:src.index('    | 0 =>')].replace(base,'Uniform2753Tail').replace('pooledFourOffer','tailOffer')
s='import '+base+'\n'+s[s.index('namespace '):]
s+=''.join(f'    | {i} => {z}\n' for i,z in enumerate(prices))
s+='''    | _ => []
  v[i.val]?.getD 0

theorem tailTotal : (∑ k, ∑ i, tailOffer k i) = 709744959 := by decide +kernel

theorem tailRoom (r : Fin 3 → Fin 28 → ℕ) (h : (∑ k, ∑ i, r k i) ≤ 160464325) :
    (∑ k, ∑ i, (tailOffer k i + r k i)) ≤ 870209284 := by
  simp only [sum_add_distrib,tailTotal]
  omega

#print axioms tailRoom
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
'''
Path('Uniform2753Tail.lean').write_text(s)
