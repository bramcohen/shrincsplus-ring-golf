"""Sensitivity of Wire and Read prices to another six measured modules."""
from pathlib import Path
from collections import defaultdict
from decimal import Decimal as D
import re,sys
from hashlib import sha256
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderJobRates2752 import data,fit,read,run

extra=defaultdict(list)
sizes={r['file']:int(r['indent']) for r in read('ReaderExtraLayout')}
for r in read('ReaderExtra'):
    m=r['module']
    if len(sys.argv)>1:
        p,=[f.parent for f in Path(sys.argv[1]).glob('*'+r['stamp']+'-*/'+m+'.log')]
        row,=[l.split('\t') for l in (p/'MANIFEST.tsv').read_text().splitlines() if l.startswith(m+'\t')]
        b=(p/(m+'.lean')).read_bytes()
        assert row[2]==r['sha256']==sha256(b).hexdigest() and row[4]=='build'
        assert (p/(m+'.trace')).read_text().strip()==row[3] and (p/(m+'.olean')).is_file()
        log=(p/(m+'.log')).read_text()
        assert not re.search(r'error:|: error|non-zero|sorry|[Kk]illed',log)
        t,=re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys\s+(\d+)\s+maximum resident set size',log)
        assert list(t[1:])==[r[k] for k in ['user','sys','rss']]
        ds=re.findall(rb'(?m)^(?:private )?(?:noncomputable )?(theorem|lemma|def) ',b)
        assert [len(b),len(ds)-ds.count(b'def'),ds.count(b'def')]==[int(r[k]) for k in ['bytes','thm','def']]
    u,s=D(r['user']),D(r['sys'])
    body=max(0,u-3)+max(0,s-D('6.4'))
    z=sizes.pop(m+'.lean')
    x,h=int(r['bytes']),int(r['thm'])
    extra[r['group']].append((r['stamp'],m,z,h,body))
    print(m,z,*[round((u+s)/v,3) for v in [h,D(x)/1000,D(z)/1000]])
assert not sizes
print('original',run(lambda r:True))
for g,a in extra.items():
    print(g,fit(g,data[g]),fit(g,a),fit(g,data[g]+a))
    data[g].extend(a)
    print('extended',run(lambda r:True))
