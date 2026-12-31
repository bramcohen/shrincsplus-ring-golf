"""Recompute all short sets, five packed image counts, and profile streams."""
from pathlib import Path
from ast import literal_eval
from collections import Counter
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
import LowBillDimensions2752 as D

def src(s):
    return D.git('show',D.MAIN+':src/Uniform2752InteriorBandSieve'+s+'.lean')
A=literal_eval(src('Chains').split('def arcsL : List Arc :=')[1].strip().splitlines()[0])
assert len(A)==69
M=2**2049-1
masks=[(2**(2064*5)-1)//(2**(2*w)-1)*(2**w-1) for w in (1,2,4,8)]
ones=(2**2064-1)//65535
def imgs(gaps):
    a=[]
    for k in range(4,9):
        z=0
        for l,h in gaps:
            n=(h-l)<<k
            if n>=2049:
                z=M
                break
            v=((1<<n)-1)<<((l<<k)%2049)
            z|=(v&M)|(v>>2049)
        a.append(z)
    x=sum(z<<(2064*i) for i,z in enumerate(a))
    for w,m in zip((1,2,4,8),masks):
        x=(x&m)+((x>>w)&m)
    x*=ones
    out=[(x>>(2064*i+2048))&65535 for i in range(5)]
    assert out==[v.bit_count() for v in a]
    return out

def generate():
    stats=Counter()
    def walk(p,h,prior,zero,g,gaps):
        stats['nodes']+=1
        if g+128-h<=36:
            age=A[p[-1]][2]+1 if h==128 else 0
            eta=int(A[p[0]][0]>0)+int(not age)
            col=7*min([2]+[A[t][2] for t in p])+age
            yield p,col,(len(p),g+128-h,eta,imgs(gaps+([(h,128)] if h<128 else [])))
        if len(p)==5:
            return
        for j in range(p[-1]+1,69):
            l,r,t,_=A[j]
            if l>h+36-g:
                break
            if l<=A[p[-1]][0] or l<prior or h>=r or (zero and not t):
                continue
            yield from walk(p+[j],r,h+1,zero or not t,g+max(0,l-h),gaps+([(h,l)] if h<l else []))
    rows=[]
    for j,(l,h,t,_) in enumerate(A[:24]):
        rows.append(list(walk([j],h,0,not t,l,[(0,l)] if l else [])) if l<=36 and h else [])
    print(stats,sum(map(len,rows)),[len(x) for x in rows])
    return rows

def main():
    assert __debug__
    rows=generate()
    short=src("ShortData")
    for i,group in enumerate(rows):
        v=literal_eval(short.split(f'def sl{i} : List (List Nat) :=')[1].split("theorem")[0].strip())
        assert v==[p for p,c,t in group]
    checked=0
    for m in range(6):
        s=src('SetsData'+str(m))
        for key,j,start,n in re.findall(r'def pc(\d+) : .*?slOf (\d+)\).drop (\d+)\).take (\d+)',s):
            data=s.split(f'def L{key} :')[1].split(':=')[1].strip().split('\n\n')[0]
            z=literal_eval(data)
            first=int(start)
            sub=rows[int(j)][first:first+int(n)]
            assert z==[[(p,t) for p,c,t in sub if c==i] for i in range(21)]
            checked+=len(sub)
    assert checked==42806
    print('verified',checked)
if __name__=='__main__':
    main()
