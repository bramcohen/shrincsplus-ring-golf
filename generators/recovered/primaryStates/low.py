from pathlib import Path
import re
root='Uniform2754ChainPrefixProofDeckB4N6'
names={}
for file in Path('.').glob(root+'E*X*.lean'):
 for e,l in re.findall('theorem cell(\\d+)x(\\d+) ',file.read_text()):names[int(e),int(l)]=file.stem
pairs=[(e,l) for e in range(6) for l in range(6-e)]
imports=sorted(set(names[p] for p in pairs))
ns='Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6'
s='import Uniform2754ChainPrefixProofReusable\n'+''.join('import '+x+'\n' for x in imports)+'namespace '+ns+'''
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
def prefixRows : List (Reusable.Entry 6 16 2) := [
'''+',\n'.join(f'  ⟨{e},{l},row{e}x{l},cell{e}x{l}⟩' for e,l in pairs)+''']
def prefixTable := Reusable.deck prefixRows
theorem prefixOK : Agrees prefixTable 6 16 2 := Reusable.checked prefixRows
#print axioms prefixOK
end
end '''+ns+'\n'
Path('Uniform2754ChainPrefixProofLowSix.lean').write_text(s)
print(len(imports),len(pairs))
