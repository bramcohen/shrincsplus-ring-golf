from pathlib import Path
p,q,r=(Path(f'Uniform2753{x}.lean') for x in ['Installed','Reference','Parity'])
assert 'sorryAx' not in r.with_suffix('.lean.log').read_text() and 'sameSources' in r.with_suffix('.lean.log').read_text()
s=p.read_text().replace('import Uniform2753Layouts','import Uniform2753Compact')
t=q.read_text()
u=r.read_text()
old=t[:t.index('def reference :')].replace('import Uniform2753Installed','import Uniform2753Layouts\nimport Uniform2753Compact')
u=old+'end\nend Uniform2753.Bridge.Tree\n'+u[u.index('namespace Uniform2753.Bridge.Tree.Levels'):]
t=t[:t.index('def build {')]+t[t.index('def reference :'):]
for i,n in enumerate(['first','middle','last']):
 s=s.replace(f'HT{i}.root_ok',f'Levels.{n}.cert').replace(f'HT{i}.root',f'Levels.{n}.shape')
 t=t.replace(f'HT{i}.rootSource',f'Levels.{n}.source')
for path,txt in [(p,s),(q,t),(r,u)]:
 print(path,path.stat().st_size,len(txt.encode()))
 path.write_text(txt)
