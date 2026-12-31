from pathlib import Path
import re
s=Path('src/Alias29Sections.lean').read_text()
a=Path('src/Alias29Images.lean').read_text()
d={k:int(v,16) for k,v in re.findall('def (CODE_\\w+|packed\\w+) : Nat := (0x\\w+)',s)}
for k in ['Keygen','Sign','Verify']:
 n,w=re.search(r'def code := unpack 32 (\d+) (0x\w+)',a.split('namespace '+k+'\n')[1]).groups()
 n=int(n)
 assert d['packed'+k]==int(w,16)<1<<(32*n)
seen={}
for k,n,o,m,c in re.findall(r'^  sectionAt .*? packed(\w+) (\d+) (\d+) (\d+) (CODE_\w+)',s,re.M):
 assert d[c]==(d['packed'+k]>>(32*int(o)))%(1<<(32*int(m)))
 seen.setdefault(c,(k,o,m))
print(len(d),len(seen),[k for k in d if k not in seen][:8])
assert len(seen)==82 and len(re.findall(r"^  sectionAt ",s,re.M))==119
