"""Lexical check of the Product timing donors and bundled pilots."""
from pathlib import Path
import re,sys,subprocess,hashlib,csv
from collections import Counter
job=Path(sys.argv[1])/'buildq/builds/P-20261230T032701-primary-capsplit3'
path=Path(sys.argv[2])
assert hashlib.sha256(path.read_bytes()).hexdigest()=='cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8'
base={l.split()[3][4:-5]:l.split()[2] for l in subprocess.check_output(['git','ls-tree','-r','cae8a714ff','src/'],text=True).splitlines() if l.endswith('.lean')}
def scan(data):
    hits=list(re.finditer(rb'^set_option Elab\.async (false|true)[ \t]*$',data,re.M))
    decls=list(re.finditer(rb'^(?:private )?(?:theorem|lemma|example)\b',data,re.M))
    return len(hits),sum(v[1]==b'true' for v in hits),len(decls),sum(not hits or d.start()<hits[0].start() for d in decls),data.count(b'decide +kernel')
out=[]
for r in csv.DictReader(path.open(),delimiter='\t'):
    m=r['module']
    src=(job/(m+'.lean')).read_bytes()
    h=hashlib.sha1(f'blob {len(src)}\0'.encode()+src).hexdigest()
    if scan(src)[0]:
        assert src.count(b'Elab.async')==1
        top=src.split(b'set_option Elab.async false')[0]
        if scan(src)[2] and not scan(src)[3] and r['retained']=='1':
            names=re.findall(rb'^namespace (\S+)',top,re.M)
            if len(names)!=1 or src.count(b'end '+names[-1])!=1 or not src.rstrip().endswith(b'end '+names[-1]):print('scope',m)
    out.append((m,int(r['retained']),int((job/(m+'.olean')).exists()),h,h==base.get(m),round(float(r['cpu'])*100),*scan(src)))
print('digest',hashlib.sha256(''.join(' '.join(map(str,r))+'\n' for r in sorted(out)).encode()).hexdigest())
for kind,rows in [('retained',[r for r in out if r[1] and r[2]]),('shared',[r for r in out if r[1] and r[2] and not re.search(r'Cell\d',r[0])]),('heavy',[r for r in out if 'ScalarCells' in r[0] or 'FullLowShape' in r[0]])]:
    print(kind,len(rows),sum(r[4] for r in rows),Counter((r[6],r[7]) for r in rows))
    A=[r for r in rows if r[6]==1 and not r[7] and r[8] and not r[9]]
    print('prefix',len(A),sum(r[5] for r in A),sum(r[8] for r in A),sum(r[10] for r in A))
    print('exceptions',[r[0] for r in rows if r not in A][:4])
for k in ('003','032','009'):
    data=subprocess.check_output(['git','show','4fd523b6f:src/WholePilotB'+k+'.lean'])
    print('pilot',k,scan(data))
shared=[r for r in out if r[1] and not re.search(r'Cell\d',r[0])]
print('shared all',sum(r[5] for r in shared))
assert sum(r[5] for r in shared)==893018
for n in (499,283,529,371):
    print(n,(60640.995204+6774.91)/2+9.4*n)
mandatory=[r for r in shared if r[2] and ('ScalarCells' in r[0] or 'FullLowShape' in r[0])]
assert len(mandatory)==9 and sum(r[5] for r in mandatory)==677491
