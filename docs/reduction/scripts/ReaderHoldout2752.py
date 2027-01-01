"""Leave the 24 measured reader sources out of the full-scope class R fit."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from statistics import median
import csv,re,subprocess,sys

data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=='302350f2f1bc7ec8e1f7cb590c70f01c01f6d83932184c7f39c7875b24e8ad40'
refs=[l.split() for l in data.decode().splitlines() if l.startswith('R ')]
sample=Path(__file__).with_name('ReaderCalibration2752.tsv')
held=set()
for row in csv.DictReader(sample.open(),delimiter='\t'):
    name='Uniform2752Reader'+row['suffix']
    matches=[r for r in refs if r[1]==name and r[3]==row['bytes']]
    record,=matches
    if len(sys.argv)>2:
        root=Path(sys.argv[2])
        from hashlib import sha1
        f,=[p for p in root.glob('*'+row['stamp']+'-*/'+name+'.lean')
            if p.with_suffix('.log').is_file()]
        b=f.read_bytes()
        assert sha256(b).hexdigest()==row['sha256']
        assert sha1(b'blob '+record[3].encode()+b'\0'+b).hexdigest()==record[2]
        assert f.with_suffix('.trace').read_text().strip()==next(
            l.split()[3] for l in (f.parent/'MANIFEST.tsv').read_text().splitlines()
            if l.startswith(name+'\t'))
    obs=max(0,float(row['user'])-3)+max(0,float(row['sys'])-6.40)
    assert abs(obs-float(record[6]))<.00001
    held.add(record[2])
assert len(held)==24 and len(refs)==188
census=subprocess.check_output(['git','show','077168a8b:docs/reduction/StepCensus2752.md']).decode()
paper=Counter()
for l in census.splitlines():
    if not re.match(r'^\| [145](\.| )',l):
        continue
    cols=[v.strip() for v in l.split('|')[1:-1]]
    if cols[3]!='4':
        continue
    tag=re.search(r'FS [RG]-R([SML])(-join)? (\d+) B / ([\d.]+) s',l)
    assert tag,l
    level,join,b,t=tag.groups()
    paper[(level,bool(join),int(b),float(t))]+=1

def q(seq,p):
    a=sorted(seq)
    j=(len(a)-1)*p
    i=int(j)
    return a[i]+(j-i)*(a[i+1]-a[i])

for key,rs in [('all',refs),('fixed',[r for r in refs if r[2] not in held]),('rest',[r for r in refs if r[2] not in held]),
               ('sample',[r for r in refs if r[2] in held])]:
    d=[int(r[5]) for r in rs]
    size=[int(r[4])/int(r[5]) for r in rs]
    cpu=[float(r[6])/int(r[5]) for r in rs]
    rates={l:(round(q(size,p)),round(q(cpu,p)+9.4/(16*(6 if key=='fixed' else median(d))),3))
           for l,p in zip('SML',[.5,.75,.9])}
    b=t=0
    for (l,join,oldb,oldt),n in paper.items():
        f=.5 if join else 1
        nb,nt=round(rates[l][0]*f),round(rates[l][1]*f,3)
        if key=='all':
            assert (nb,nt)==(oldb,oldt)
        b+=n*nb
        t+=n*nt
    print(key,len(rs),sum(d),median(d),rates,round(q([float(r[7]) for r in rs],.95),2),
          sum(paper.values()),b,round(t,3))
