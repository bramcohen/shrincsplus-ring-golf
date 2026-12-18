import pathlib,re
root='Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount'
for h,n in [(10,3051),(11,6121)]:
 old=pathlib.Path(f'Uniform2754ChainLateProofH{h}.lean').read_text()
 expr=old[old.index('theorem result'):old.index('end '+root)]
 txt=f'''import Uniform2754ChainLateProofAppend
namespace {root}.Computed{h}
open Make
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

def pages := latePages {h} {n}
def table := lookup pages
'''
 ranges=[(int(a),int(k)) for a,k in re.findall(r'row(\d+)',old) if False] if False else []
 for name in re.findall(r'^import (\w+Rows\d+)',old,re.M):
  src=pathlib.Path(name+'.lean').read_text()
  a,k=map(int,re.search(r'theorem row(\d+) : ∀ i : Fin (\d+)',src).groups())
  ranges.append((a,k))
  txt+=f'private theorem c{a} : Chunk {h} table {a} {k} := by unfold Chunk; decide +kernel\n'
 assert sum(k for _,k in ranges)==n
 proof='start c0'
 for start,_ in ranges[1:]:proof=f'extend ({proof}) c{start}'
 txt+=f'theorem checked : ∀ i : Fin {n}, check {h} table i.val = true :=\n  {proof}\n'+expr+f'end {root}.Computed{h}\n'
 path=pathlib.Path(f'Uniform2754ChainLateProofComputed{h}.lean')
 path.write_text(txt)
 print(path,len(txt.encode()))
