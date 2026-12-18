from pathlib import Path
p=Path('/tmp/primaryStates')
s='import Uniform2753EightCompact\n'+Path('Uniform2753EightPages.lean').read_text().split('\n',1)[1].split('/-- Only')[0]
s+='namespace Spot\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 28000\nset_option Elab.async false\n'
for line in (p/'spot.out').read_text().splitlines():
 i,a,b=map(int,line.split())
 if i not in (1,2):continue
 v=next(x.split()[3:] for x in (p/'joint.in').read_text().splitlines() if x.startswith(f'7 16 {i} '))
 s+=f'def v{i} (_ : Fin 44) (d : ℕ) : ℕ := [{",".join(v)}][d]?.getD 0\n'
 s+=f'theorem kept{i} : (eightPages 16 7 v{i} {31+i}).kept false ⟨0,0,0,0,0,0,0⟩ = {a} := by rw [eightCompact _ _ _ _ (by decide) (by decide)]; decide +kernel\n#print axioms kept{i}\n'
 s+=f'theorem pool{i} : (eightPages 16 7 v{i} {31+i}).other true 1 2 = {b} := by rw [eightCompact _ _ _ _ (by decide) (by decide)]; decide +kernel\n#print axioms pool{i}\n'
s+='end Spot\nend SheetMass\nend\nend Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut\n'
Path('Uniform2753EightSpot.lean').write_text(s)
