"""Read the recorded supplier and split the actual pointwise front demand."""
import re,subprocess
from collections import Counter,defaultdict
from ast import literal_eval
from pathlib import Path
def show(ref):
    return subprocess.check_output(['git','show',ref],cwd=Path(__file__).resolve().parents[3],text=True)
def read(n):
    return show('1b6c24256:src/Uniform2752Retained'+n+'.lean')
def main():
    a=read('Arithmetic')
    d=read('Dated')
    b=show('8094f0511934f17a8e8b054f0d1b22bd21e299dd')
    rows={int(r):literal_eval(l) for r,l in re.findall(r'\| (\d+) => (\[[^\]]+\])',b.split('def rowL :')[1])}
    front={k:int(x,16) for k,x in re.findall(r'def (front[0-9]+) : ℕ := (0x[0-9a-f]+)',a)}
    data={(int(e),int(j),int(t)):front[x.split(',')[-1].strip()] for e,j,t,x in re.findall(r'def a(\d+)_(\d+)_([01]) : Raw := ⟨(.*?)⟩',a)}
    assert len(rows)==20 and len(data)==612 and len(front)==59
    book=show('1b6c24256:src/Uniform2752LargeFirstBook29.lean')
    numbers=show('1b6c24256:src/Alias29WaveNumbers.lean')
    cap=int(re.search(r'def cap29 : ℕ := ([0-9]+)',numbers)[1])
    u,dn=[int(re.search(r'def '+k+r' : ℕ := (0x[0-9a-f]+)',book)[1],16) for k in ('u','d')]
    def reach(w,s):
        assert 1<=s<=45
        return w>>(16*(46-s)) & 4095
    def K(s):
        return min(reach(cap,s),reach(u,s),reach(dn,s+1))
    caps=[max(K(j+12+k) for j in range(26))+29*((1<<(k+2))-1) for k in range(5)]
    print('caps',caps)
    assert caps==[289,405,637,1101,2029]
    print('inputs',len(rows),len(data),len(front))
    classes=defaultdict(set)
    counts=Counter()
    tight=Counter()
    prices=defaultdict(set)
    keys=defaultdict(set)
    tcount=0
    for e in (1,2,3,4,5,8,13,20,33):
        rates=a.split(f'def rates{e} (')[1].split(':=')[1].split('\n\n')[0].strip().splitlines()
        assert len(rates)==36
        for j,row in enumerate(rates):
            use=f'a{e}_{j}_0' if j<4 else f'(if b then a{e}_{j}_1 else a{e}_{j}_0)'
            assert row.strip()==(f'if j = {j} then {use} else' if j<35 else use)
        parts=d.split(f'def datedRow{e} (')[1].split('\n\n')[0]
        lines=re.findall(r'if j = (\d+) then \(if b then (0x[0-9a-f]+) else (0x[0-9a-f]+)\)',parts)
        assert len(lines)==36
        for j,(jj,y,n) in enumerate(lines):
            assert int(jj)==j
            for t in range(1+(j>=4)):
                word=int(y if t else n,16)
                r=(max((word>>(16*s))%65536 for s in range(j+1,j+(3 if t else 10)))+31)//32
                f=min(2,max(0,5-j))
                if t:
                    x=(r*(r-1)*(r-2)*2**224+2048**3-1)//2048**3
                    vec=[0,x if not f else 0,x*(2-f),0,0,0,0]
                    tcount+=1
                else:
                    counts[r,f]+=1
                    keys[r].add(f)
                    vec=rows[r][7*f:7*f+7]
                classes[t,r,f].add(data[e,j,t])
                assert len(vec)==7
                for z,v in enumerate(vec):
                    target=(data[e,j,t]>>(225*z))%(1<<225)
                    assert v<=target,(e,j,t,r,f,z,v,target)
                    prices[t,r,f,z].add(target)
                    tight[t,v==target]+=1
    assert len(classes)==59 and all(len(v)==1 for v in classes.values())
    assert len(set.union(*classes.values()))==59
    assert tight[0,True]==2268 and tight[1,True]==2016
    print('true keys',sorted((r,f) for t,r,f in classes if t))
    print('false',sum(counts.values()),len(counts),'true',tcount)
    print('tight',sorted(tight.items()))
    print('prices',len(prices),sum(map(len,prices.values())))
    for r in sorted(keys):
        print(r,*[counts[r,f] for f in range(3)])

def path_summary(root):
    from hashlib import sha256
    def get(file,h):
        raw=(root/file).read_bytes()
        assert sha256(raw).hexdigest()==h
        return [x.split() for x in raw.decode().splitlines()]
    front={r[0]:int(r[5]) for r in get('front.tsv','363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88')}
    cuts={r[0]:tuple(map(int,r[6:])) for r in get('cuts','095f2f2861e65ee1691c1627fe6db1e7b5f71e68ae9b2c683d1321d3b38f1f09')}
    edges={r[0]:set(r[1:]) for r in get('edges','3aacc37dd5712f2ef4ab8221c16061c3607d1845510e8aa195a4a38aef17a2f6')}
    target='Uniform2752RetainedFrontBound'
    assert set(front)-cuts.keys()=={target}
    assert not [k for k,x in edges.items() if target in x]
    rates=[30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66]
    seeds={'Uniform2752RetainedFrontExtraR'+str(r) for r in rates}
    assert seeds==edges[target]
    todo=list(seeds)
    seen=set()
    while todo:
        x=todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(edges[x]-seen)
    assert set(front)-seen=={target}
    groups=Counter()
    for n,v in front.items():
        before,after=cuts.get(n,(v,v))
        assert before==v
        tag=next((t for t in ('BinsData','ShortData','SetsData','ColData','ColGroups','FrontAgg','FrontExtraR','FrontMainR','FrontBound','FrontMenus') if t in n),'other')
        groups[tag]+=after
    print('support',len(front),sum(front.values()),sum(groups.values()))
    print('groups',sorted(groups.items()))

if __name__=='__main__':
    import sys
    main()
    if len(sys.argv)>1:path_summary(Path(sys.argv[1]))
