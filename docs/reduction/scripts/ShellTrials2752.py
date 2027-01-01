"""Source trial on the RoleComparison hand-src snapshot, with no pruning credit."""
from pathlib import Path
from hashlib import sha256
import sys

root=Path(sys.argv[1])
out={}
def source(n):
    return (root/(n+'.lean')).read_text()
def replace(n,t):
    s=source(n)
    assert len(t)<len(s)
    out[n]=t
    print(n,len(s.encode()),len(t.encode()),len(s.encode())-len(t.encode()))

for n in ['ReaderPopulationGates2752','Uniform2752ReaderPopulationPath']:
    replace(n,'')
for n,key in [('Uniform2752ReaderPhysical','variable (a : ShrincsGolf.Adversary images2752.sizes)'),
              ('Uniform2752ReaderLogAssembly','variable {K Z I : Type}')]:
    s=source(n)
    replace(n,s[:s.index(key)]+s[s.rindex('end\nend Short'):])
n='Uniform2754TransportBottomDriverOuterServiceNormalized'
s=source(n)
t=s[:s.index('include hs coupled')]+s[s.index('end Services\nnamespace Services'):]
assert t.count('physicalMean')==1
replace(n,t.replace('refine physicalMean','refine normalized'))
n='SignLogCapActive2752'
s=source(n)
replace(n,s[:s.index('variable (sk : SecretKey)')]+s[s.index('end\n#print axioms packet_mem'):])
n='SignLogCapPhysical2752'
t=source(n)
t=t[:t.index('theorem PhysicalRows.search')]+t[t.index('def PhysicalRows.input'):]
fields=s[s.index('  replay :='):s.index('end\n#print axioms packet_mem')]
fields=fields[:fields.index('    (work i j')] + '''    LogRows.Orders.CapReached.pass
      (h := header (p := p) (i := k) (packet_mem cover _ _ _))
      (u := Refresh.paint (lockedRun (initialState sub .sign (sk,m))
        (LogRows.C (initialState sub .sign (sk,m)) D)
        (footPhys (LogRows.C (initialState sub .sign (sk,m)) D) (LogRows.R D)) fs) x.1 w)
      (fun reach => (work i j fs x live ready a p sel k active w reach).local_order)
      (logReplay sk m (initialState sub .sign (sk,m)) cover)
'''
t=t.replace(':=\n  cap_input sk m mark cover work.search\n','where\n'+fields)
t=t.replace('#print axioms PhysicalRows.search','#print axioms PhysicalRows.input')
out[n]=t
print(n,len(source(n).encode()),len(t.encode()),len(source(n).encode())-len(t.encode()))
for role in [False,True]:
    print('machine' if role else 'reduction',
          sum(len(source(k).encode())-len(v.encode()) for k,v in out.items() if k.startswith('SignLog')==role))
digest=sha256()
for k,t in sorted(out.items()):
    digest.update(k.encode()+b'\0'+t.encode()+b'\0')
print(digest.hexdigest())
if len(sys.argv)>2:
    d=Path(sys.argv[2])
    d.mkdir()
    for k,v in out.items():
        if v:
            (d/(k+'.lean')).write_text(v)
