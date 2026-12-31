"""Audit paired sources and, optionally, exact fresh queue logs. No builds."""
from decimal import Decimal
from pathlib import Path
from hashlib import sha256
import re
import sys

SRC = Path(__file__).resolve().parents[3] / 'src'
TARGETS = [('J1','SieveKept','Uniform2752InteriorBandSieveShortData','c5'),
           ('J2','LatePowers','LateDirectPool4','sum4_28_true'),
           ('J3','LateAxes','LateDirectPool4','sum4_28_false')]

def audit(stem, original, theorem):
    names = [stem + arm + '2752' for arm in ('Control','Pilot')]
    def source(name):
        return (SRC / (name+'.lean')).read_text()
    control, pilot = map(source,names)
    header = control.split('theorem ')[0].replace(names[0],names[1])
    assert pilot.startswith(header)
    assert control.count('theorem ')==1
    block = control.split('theorem ')[1].split('\n\n')[0]
    assert block.startswith(theorem+' :') and 'theorem '+block in source(original)
    statement = 'theorem '+block.split(':=')[0]+':='
    assert pilot.count(statement)==1
    for body in (control,pilot):
        decls = re.findall(r'^theorem (\w+) ',body,re.M)
        assert decls == re.findall(r'^#print axioms (\w+)$',body,re.M)
        assert body.count('decide +kernel')==1
    print(theorem,sha256(statement.encode()).hexdigest(),
          len(pilot.encode())-len(control.encode()))
    return names

def axioms(text, name):
    for arg in re.findall(r'^#print axioms (\w+)$',(SRC/(name+'.lean')).read_text(),re.M):
        pat = r"'(?:[\w.]+\.)?"+arg+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        reports = re.findall(pat,text)
        assert len(reports)==1,(name,arg,len(reports))
        used = [s.strip() for s in reports[0].split(',') if s.strip()]
        assert set(used) <= {'propext','Quot.sound','Classical.choice'},(name,arg,used)
        print(name,arg,used)

def score(job,name):
    base = job/name
    assert base.with_suffix('.lean').read_bytes()==(SRC/(name+'.lean')).read_bytes(),name
    assert base.with_suffix('.olean').stat().st_size>0,name
    text = base.with_suffix('.log').read_text()
    assert 'error:' not in text,name
    axioms(text,name)
    [timing] = re.findall(r'([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys',text)
    [peak] = re.findall(r'(\d+)\s+maximum resident set size',text)
    wall,user,system = map(Decimal,timing)
    print(name,wall,user,system,peak)
    return user+system

if __name__=='__main__':
    assert __debug__ and len(sys.argv) in (1,3)
    jobs = list(map(Path,sys.argv[1:]))
    names = [(key,audit(stem,original,th)) for key,stem,original,th in TARGETS]
    if jobs:
        deltas=[]
        for key,pair in names:
            c,p = [score(job,name) for job,name in zip(jobs,pair,strict=True)]
            deltas.append((key,p-c))
        for key,d in deltas:
            print(key,'compile CPU delta',d)
