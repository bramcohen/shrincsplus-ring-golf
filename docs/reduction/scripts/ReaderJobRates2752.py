"""Omit one timed build job at a time from six FullScope operation prices."""
from collections import defaultdict,Counter
from pathlib import Path
from decimal import Decimal as D
import csv,re,subprocess

folder=Path(__file__).parent
def read(stem):
    return list(csv.DictReader((folder/(stem+'2752.tsv')).open(),delimiter='\t'))
layout={r['file']:int(r['indent']) for r in read('ReaderCalibrationLayout')}
data=defaultdict(list)
for r in read('ReaderCalibration'):
    g=r['group'].replace('Assembly','Wire')
    u,s=D(r['user']),D(r['sys'])
    body=u+s if g=='Cache' else max(0,u-3)+max(0,s-D('6.4'))
    data[g].append((r['stamp'],r['suffix'],layout['Uniform2752Reader'+r['suffix']+'.lean'],
                    int(r['thm']),body))
rows=defaultdict(Counter)
census=subprocess.check_output(['git','show','552d8ff54:docs/reduction/StepCensus2752.md']).decode()
for l in census.splitlines():
    if not re.match(r'^\| [124589](\.| )',l):
        continue
    cols=[v.strip() for v in l.split('|')[1:-1]]
    if cols[3]!='4':
        continue
    m=re.search(r'FS [RG]-(\w+)×([\d.]+) (\d+) B / ([\d.]+) s',l)
    assert m,l
    g,f,b,t=m.groups()
    rows[g][float(f),int(b),float(t)]+=1
assert data.keys()==rows.keys()

def fit(g,part):
    z=sum(r[2] for r in part)
    d=sum(r[3] for r in part)
    cpu=float(sum(r[4] for r in part))+(0 if g=='Cache' else 9.4*len(part)/16)
    b=t=0
    for (f,oldb,oldt),n in rows[g].items():
        nb,nt=round(z*f/d),round(cpu*f/d,3)
        if len(part)==4:
            assert (nb,nt)==(oldb,oldt),(g,f,nb,nt,oldb,oldt)
        b+=n*nb
        t+=n*nt
    return b,round(t,3)

def run(criterion):
    b=t=0
    for g,a in data.items():
        kept=[r for r in a if criterion(r)]
        if not kept:
            return None
        x,y=fit(g,kept)
        b+=x
        t+=y
    return b,round(t,3)

if __name__ == "__main__":
    for g,a in data.items():
        print(g,sum(rows[g].values()),fit(g,a))
    print('base',run(lambda r:True))
    for j in sorted(set(r[0] for a in data.values() for r in a)):
        print(j,run(lambda r:r[0]!=j))
    for a in data.values():
        for x in a:
            print(x[1],run(lambda r:r!=x))
