"""Rank named closed decision donors from historical module accounts."""
from fractions import Fraction as F
from pathlib import Path
import re
import sys
from hashlib import sha256
sys.path.insert(0,str(Path(__file__).resolve().parent))
import LowBillDimensions2752 as D

def weight(src,n,t):
    if n.endswith('SieveShortData'):
        return max(1,src.split('def sl'+t[1:]+' :')[1].split('theorem')[0].count('\n  ['))
    if 'SieveSetsData' in n:
        return int(re.search(r'def pc'+t[2:]+r' : .*?take (\d+)',src)[1])
    if n.startswith('LateDirectPool'):
        _,d,i=t.split('_')
        d=int(d)
        # Family 5 false-output pilots interpolated as relative weights only.
        return 871+29*F(d,10) if d<=10 else 900+950*F(d-10,18)
    if n.startswith('LateDirectPrefix') and n[-1]!='0':
        return 11-int(t.split('_')[1])
    return 1

def rank(cpu):
    assert sha256(cpu.read_bytes()).hexdigest()=='39ee5b4c51539807bc2cb2e8fc32811c47c142a94e9fe6a6fd627a56244c6e62'
    times={}
    for row in cpu.read_text().splitlines():
        g,n,_,u,_=row.split()
        assert g[0] in '456'
        times[n]=F(u)
    assert len(times)==266
    for family,secs in [('Pool',[20185,22261,21072,104339,81054]),
                        ('Prefix',[1523,7672,8322,8769,12470,11936])]:
        for i,t in enumerate(secs):
            times['LateDirect'+family+str(i+int(family=='Pool'))]=F(t,100)
    data=[]
    for n,tm in times.items():
        rev=D.SOURCE if n.startswith('Source') else D.MAIN
        src=D.git('show',rev+':src/'+n+'.lean')
        parts=re.split(r'(?m)^(?:(?:noncomputable|private|protected) )*(theorem|lemma|def|example)\s+(\S+)',src)
        keys=[t for kind,t,s in zip(parts[1::3],parts[2::3],parts[3::3])
              if kind in ('theorem','lemma') and 'decide +kernel' in s]
        if not keys:
            continue
        w=[weight(src,n,t) for t in keys]
        for t,v in zip(keys,w):
            data.append((tm*v/sum(w),n,t,tm,len(keys)))
    return sorted(data,key=lambda x:(-x[0],x[1],x[2]))

if __name__=='__main__':
    data=rank(Path(sys.argv[1]))
    print(len(data),len({n for _,n,*_ in data}))
    for group in ['all','historical','pool']:
        top=[a for a in data if group=='all' or a[1].startswith('LateDirect')==(group=='pool')][:30]
        print(group,float(sum(r[0] for r in top)))
        for i,(t,n,k,tm,c) in enumerate(top):
            print(i+1,n,k,round(float(t),3),float(tm),c)
