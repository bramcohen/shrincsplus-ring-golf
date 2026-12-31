"""Print the reader sample and rates. Optional first argument is the queue builds directory."""
from pathlib import Path
from collections import defaultdict
from statistics import median
from decimal import Decimal as D
from hashlib import sha256
import re,sys

sample=Path(__file__).with_name('ReaderCalibration2752.tsv')
def measured(root,stamp,name):
    jobs=list(root.glob('*'+stamp+'-*'))
    jobs=[p for p in jobs if (p/'MANIFEST.tsv').is_file() and (p/(name+'.log')).is_file()]
    assert len(jobs)==1,(stamp,name,jobs)
    p=jobs[0]
    row,=[line.split('\t') for line in (p/'MANIFEST.tsv').read_text().splitlines()
          if line.startswith(name+'\t')]
    assert row[4]=='build' and (p/(name+'.olean')).is_file()
    b=(p/(name+'.lean')).read_bytes()
    digest=sha256(b).hexdigest()
    assert digest==row[2]
    log=(p/(name+'.log')).read_text()
    assert not re.search(r'error:|: error|non-zero|sorry|[Kk]illed',log)
    t,=re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys\s+(\d+)\s+maximum resident set size',log)
    decls=re.findall(r'(?m)^(?:private )?(?:noncomputable )?(def|theorem|lemma) ',b.decode())
    return list(map(str,[len(b),len(decls)-decls.count('def'),decls.count('def'),*t[1:],digest]))

def rates(records):
    for field in range(2):
        r=[c[field] for c in records]
        for unit in [2,3]:
            v=[c[field]/c[unit] for c in records]
            yield ' / '.join(f'{x:.3f}' for x in
                [sum(r)/sum(c[unit] for c in records),min(v),median(v),max(v)])

def show(values):
    print('| '+' | '.join(map(str,values))+' |')

groups=defaultdict(list)
for line in sample.read_text().splitlines()[1:]:
    g,n,stamp,*values=line.split()
    if len(sys.argv)>1:
        assert measured(Path(sys.argv[1]),stamp,'Uniform2752Reader'+n)==values
    b,h,d,u,s,rss=map(D,values[:-1])
    cpu=u+s
    adj=max(0,u-3)+max(0,s-D('6.40'))
    groups[g].append((cpu,adj,h,b/1000,rss,d))
    show([g,n,stamp,b,h,d,u,s,rss,f'{cpu/h:.3f}',f'{cpu*1000/b:.3f}'])
assert len(groups)==6 and all(len(a)==4 for a in groups.values())
groups['All']=sum(groups.values(),[])
print()
for g,a in groups.items():
    show([g,*rates(a)])
a=groups['All']
print('totals',*(sum(row[i] for row in a) for i in range(4)),max(row[4] for row in a),sum(row[5] for row in a))
for g,a in groups.items():
    h=sum(row[2] for row in a)
    show([g,h,sum(row[5] for row in a),int(1000*sum(row[3] for row in a)),
          f'{1000*sum(row[3] for row in a)/h:.1f}',sum(row[0] for row in a),
          sum(row[1] for row in a),max(row[4] for row in a)])
