"""Generate Lean stripe records. Pass source and output directories, then stripe indices."""
import re,sys,ast,pathlib
def bases(source):
 t=(source/'Uniform2754RimArithmeticDefReducedAtoms.lean').read_text()
 return [[list(map(int,z.split(','))) for z in re.findall('⟨([0-9,]+)⟩',a)] for a in re.findall(r'def basis\d+ : List Basis := \[([^\]]*)\]',t)]
def values(base,p,n):
 ds=[(p>>k)%8 for k in (9,6,3,0)]
 idx=sum((d>>2)<<(3-i) for i,d in enumerate(ds))
 terms=[]
 for a,b,w,*ss in base[idx]:
  x=sum(ss[3*i]*(d>>1&1)+ss[3*i+1]*(d&1) for i,d in enumerate(ds))
  y=sum(ss[3*i+2]*(d&1) for i,d in enumerate(ds))
  bits=11+19*n
  terms.append((a+(b<<bits),x+(y<<bits),w))
 return [sum(w*a**c*b**f for a,b,w in terms) if c+f<=n else 0 for c in range(n+1) for f in range(n+1)]
import hashlib

source,out=map(pathlib.Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
base=bases(source)
assert len(base)==16 and all(len(v)==315 for v in base)
for i in sys.argv[3:]:
 old='Uniform2754RimArithmeticReduced'+(i if i.startswith('Bank') else 'Stripe'+i)
 new='Uniform2754RimArithmeticReduced'+('Rank'+i[4:] if i.startswith('Bank') else 'Packed'+i)
 raw=(source/(old+'.lean')).read_bytes()
 names=[]
 def rebuild(m):
  name,p,n,l=m.groups()
  assert ast.literal_eval(l)==values(base,int(p),int(n))
  names.append(name)
  return f'def {name} : Record := ⟨frontPattern {p}, {n}, eval% rankRows (quickRanks (frontPattern {p})) {n}⟩'
 text=re.sub(r'def (r(?:Stripe|Bank)\d+) : Record := ⟨frontPattern (\d+), (\d+), (\[.*\])⟩',rebuild,raw.decode())
 assert len(names)==text.count('def bBank' if i.startswith('Bank') else 'def bStripe')>0
 text=text.replace('import Uniform2754RimArithmeticReducedCore','import ShrinkRankRows2752')
 (out/(new+'.lean')).write_text(text)
 print(i,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()),len(names))
 if i in ('1','4') or i.startswith('Bank'):
  ns=text.splitlines()[2].split()[1]
  audit='import '+old+'\n'+text.replace(ns,ns+'.Trial'+i)
  original=','.join(names)
  trial=','.join('Trial'+i+'.'+n for n in names)
  audit+=f'''
namespace {ns}
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
theorem sameRecords{i} : [{trial}] = [{original}] := rfl
#print axioms sameRecords{i}
end {ns}
'''
  (out/('ShrinkRankAudit'+i+'2752.lean')).write_text(audit)
