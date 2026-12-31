"""Score three explicitly selected fresh queue job directories in B003 B032 B009 order."""
from decimal import Decimal as D
from pathlib import Path
import hashlib
import re
import sys

PLAN = [
    ('B003', 21, '4a65b1722e4a1f91347a6411c8183ec3c89987c769fcd2dbff76c519f951d028'),
    ('B032', 60, '54b451354791e85f23209a556b811dcd4b614d345777cee8c86996d8c7ddb488'),
    ('B009', 66, '29df4532d0b23c52d9709f09adfbc0860dafbeb9bb6e819bc9fa12967198f7eb'),
]

def timing(text):
    if re.search(r'terminated abnormally|memory_exception|uncaught exception|error:|error\(|\bsorryAx\b',text):
        raise ValueError('failed check or abnormal termination')
    (elapsed,user,system), = re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',text)
    peak, = re.findall(r'(\d+)\s+maximum resident set size',text)
    return D(elapsed),D(user),D(system),int(peak)

def clipped(user,system):
    return max(D(0),user-3)+max(D(0),system-D('6.40'))

def measure(directory,plan,prefix='WholePilot'):
    shard,probes,h=plan
    name=prefix+shard
    source=(directory/(name+'.lean')).read_bytes()
    if hashlib.sha256(source).hexdigest()!=h:
        raise ValueError('different source')
    if not (directory/(name+'.olean')).is_file() or not (directory/(name+'.olean')).stat().st_size:
        raise ValueError('missing olean')
    report=(directory/'build.out').read_text()
    if not re.search(r'^built \d+ failed 0 ',report,re.M) or re.search('^'+name+r' rc [1-9]',report,re.M):
        raise ValueError('job did not finish successfully')
    text=(directory/(name+'.log')).read_text()
    values=timing(text)
    results=re.findall(r"'[^'\n]+' (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])",text)
    for result in results:
        print(result)
    if len(results)!=probes:
        raise ValueError(f'expected {probes} axiom reports, found {len(results)}. Inspect log manually')
    for result in results:
        if 'depends on axioms:' in result:
            names=result.split('depends on axioms: [',1)[1][:-1]
            if set(s.strip() for s in names.split(','))-{'propext','Classical.choice','Quot.sound'}:
                raise ValueError('nonstandard axiom report')
    return values

def score(paths):
    if len(paths)!=3:
        raise ValueError('give exactly three job directories')
    total=D(0)
    valid=True
    for job,plan in zip(paths,PLAN,strict=True):
        try:
            wall,user,system,rss=measure(job,plan)
        except (OSError,ValueError) as e:
            print(plan[0],'unscored',e)
            valid=False
            continue
        c=clipped(user,system)
        print(plan[0],job.name,'wall',wall,'user',user,'system',system,'peak',rss,'clipped',c)
        total+=c
    if not valid:
        raise SystemExit('incomplete triple')
    print('total',total,'TR6 absolute error',abs(total-D('74.82')),'TR7 absolute error',abs(total-D('248.12')))

if __name__=='__main__':
    if sys.argv[1:]==['--self-test']:
        assert __debug__
        assert clipped(D('2.90'),D('6.51'))==D('0.11')
        assert clipped(D('3.07'),D('6.01'))==D('0.07')
        assert sum(clipped(D(u),D('6.40')) for u in ('12.86','26.20','44.76'))==D('74.82')
        test='1.23 real 0.43 user 0.56 sys\n777 maximum resident set size'
        assert timing(test)==(D('1.23'),D('0.43'),D('0.56'),777)
        for invalid in ('time: command terminated abnormally\n'+test,test+'\n'+test,'',test+' error: failed'):
            try:timing(invalid)
            except ValueError:continue
            raise AssertionError('accepted invalid timing')
        print('self-test passed')
    else:
        score(list(map(Path,sys.argv[1:])))
