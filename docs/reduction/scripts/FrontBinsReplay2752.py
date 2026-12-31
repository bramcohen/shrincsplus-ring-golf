"""Recompute all retained gap lists and bins from the historical AggData."""
from ast import literal_eval
from hashlib import sha256,sha1
from pathlib import Path
from collections import defaultdict,Counter
from functools import cache
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
from FrontConsumer2752 import show
from FrontInputs2752 import REV

def run(path):
    assert __debug__
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
    refs={n:h for n,h,*_ in map(str.split,raw.decode().splitlines())}
    def source(n):
        m='Uniform2752'+n
        data=show(REV+':src/'+m+'.lean').encode()
        assert sha1(b'blob %d\0'%len(data)+data).hexdigest()==refs[m],m
        return data.decode()
    arcs=sorted((max(0,2*x-1)*2**(6-k),min(128,(2*x+1)*2**(6-k)),k,x)
                for k in range(6) for x in range(2**k+1))
    assert len(arcs)==69
    @cache
    def counts(last,prior,zero):
        lo,hi,age,_=arcs[last-1] if last else (0,0,0,0)
        out=Counter({(0,128-hi,0,age+1 if last and hi==128 else 0,2):1})
        for j in range(last,69):
            l,h,k,_=arcs[j]
            if max(lo+1 if last else 0,prior)>=l+1 or hi>=h or (zero and k==0):
                continue
            child=counts(j+1,hi+1 if last else 0,zero or k==0)
            for (m,g,a,z,e),c in child.items():
                out[m+1,g+max(0,l-hi),k+1 if l==0 else 0,z,min(e,k)]+=c
        return out
    computed=counts(0,0,False)
    counts.cache_clear()
    minimal={}
    weighted=Counter()
    for z in range(7):
        text=source('InteriorBandSieveMinimalTable'+str(z))
        for a in range(7):
            for e in range(3):
                assert f'| {a}, {e} => t{a}{e}' in text
                body=text.split(f'def t{a}{e} : List (Nat × Nat) := ')[1].splitlines()[0]
                data=literal_eval(body)
                assert len(data)==len(dict(data))
                for t,v in data:
                    m,g=divmod(t,129)
                    minimal[m,g,a,z,e]=v
                    fee=max(13,2**(a+1)-1)*max(7,2**z-1)
                    weighted[m,(a==0)+(z==0),7*e+z,g]+=fee*v
    assert minimal==computed
    print('minimal',len(minimal),sum(minimal.values()))
    agg=defaultdict(list)
    gaps=[set() for _ in range(102)]
    for z in range(7):
        text=source('InteriorBandSieveAggData'+str(z))
        for a in range(3):
            for e in range(3):
                assert f'| {a}, {e} => d{a}{e}' in text
                body=text.split(f'def d{a}{e} : List (Nat × Nat) := ')[1].splitlines()[0]
                data=literal_eval(body)
                assert len(data)==len(dict(data))
                for t,v in data:
                    m,g=divmod(t,129)
                    assert 0<=m<34 and 0<v<2**50
                    agg[m,e,7*a+z].append((g,v))
                    if (m,g)!=(3,0):
                        gaps[3*m+e].add(g)
    assert weighted=={(m,e,c,g):v for (m,e,c),entries in agg.items() for g,v in entries}
    saved=source('RetainedFrontGaps').split('def gapTab : List (List Nat) :=')[1].split('def gapOf')[0]
    assert list(map(sorted,gaps))==literal_eval(saved.strip())
    print('aggregate',sum(map(len,agg.values())),'gaps',sum(map(len,gaps)))
    E={0:1}
    totals=[0,0,0,0]
    digest=sha256()
    for i in range(34):
        assert sum(E.values())==109**i
        table=source('InteriorBandSieveBinsData'+str(i))
        rows=literal_eval(table.split('def rows : Rows :=')[1].split('theorem')[0].strip())
        got={}
        assert len({(m,e) for m,e,_ in rows})==len(rows)
        for m,e,ls in rows:
            assert 0<=m<34 and 0<=e<3
            assert [l for l,_ in ls]==sorted({l for l,_ in ls},reverse=True)
            for l,pairs in ls:
                assert 0<=l<129 and pairs and len(pairs)==len(dict(pairs))
                for c,v in pairs:
                    assert 0<=c<21 and 0<v<2**288
                    got[m,e,l,c]=v
        expected=defaultdict(int)
        for m in range(i,34):
            for e in range(3):
                valid=gaps[3*m+e]
                if not valid:continue
                ceiling=max(valid)
                for c in range(21):
                    for g,v in agg.get((m-i,e,c),[]):
                        if g<i:continue
                        for d,count in E.items():
                            l=max(0,g-d)
                            if l<=ceiling:
                                expected[m,e,l,c]+=v*count
        assert expected==got,i
        for key,v in sorted(expected.items()):
            digest.update(bytes([i,*key])+v.to_bytes(36,'little'))
        totals[0]+=len(rows)
        totals[1]+=sum(len(ls) for m,e,ls in rows)
        totals[2]+=len(got)
        totals[3]=max(totals[3],max((v.bit_length() for v in got.values()),default=0))
        new=defaultdict(int)
        for d,count in E.items():
            for age in [3,4,5]:
                new[min(128,d+2**(7-age))]+=(2**(age+1)-1)*count
        E=new
    print('keys lows cells bits',*totals)
    print('domain',34*34*3*129*21,'zero',34*34*3*129*21-totals[2])
    print(digest.hexdigest())

if __name__=='__main__':
    run(Path(sys.argv[1])/'front.tsv')
