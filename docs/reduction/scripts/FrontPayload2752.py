"""Intersect SS, CS and sparse bin encodings with the historical retained front."""
from pathlib import Path
import re,sys
from ast import literal_eval
from collections import Counter
from hashlib import sha1,sha256

def clean(text):
    for _ in range(8):
        if '/-' not in text:break
        text=re.sub(r'/-((?!/-|-/)[\s\S])*?-/',' ',text)
    return ''.join(x.strip()+'\n' for x in re.sub(r'--[^\n]*','',text).splitlines() if x.strip())

def pack(i,rows,include):
    out=[]
    for m,e,ls in rows:
        tag=102*i+3*m+e
        assert m<34 and e<3 and tag<4096
        fields=[(tag,12),(len(ls),8)]
        cols=[0]*21
        for low,pairs in ls:
            fields.extend([(low,8),(len(pairs),5)])
            for c,v in pairs:
                assert c<21 and low<129 and v<2**288
                cols[c]+=v<<(288*low)
                fields.append((c,5))
                if include:
                    fields.extend([(v.bit_length(),8),(v,v.bit_length())])
        a=0
        for x,b in reversed(fields):
            assert 0<=x<1<<b
            a=(a<<b)+x
        out.append(hex(a))
        def get(b):
            nonlocal a
            a,x=divmod(a,1<<b)
            return x
        key=get(12)
        assert divmod(key,102)==(i,3*m+e)
        decoded=[]
        for _ in range(get(8)):
            low=get(8)
            pairs=[]
            for _ in range(get(5)):
                c=get(5)
                if include:
                    v=get(get(8))
                else:
                    v=(cols[c]>>(288*low))%2**288
                pairs.append((c,v))
            decoded.append((low,pairs))
        assert not a and decoded==ls
    return out

def main():
    assert __debug__
    root=Path(sys.argv[1])
    front=(root/'front.tsv').read_bytes()
    cuts=(root/'cuts').read_bytes()
    assert sha256(front).hexdigest()=='363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
    assert sha256(cuts).hexdigest()=='095f2f2861e65ee1691c1627fe6db1e7b5f71e68ae9b2c683d1321d3b38f1f09'
    cut={n:list(map(int,parts)) for n,*parts in (l.split() for l in cuts.decode().splitlines())}
    stats={k:Counter() for k in ('SS','CS','bins')}
    words=[[],[]]
    for line in front.decode().splitlines():
        name,h,rev,kind,size,after,decls=line.split()
        match=re.fullmatch('Uniform2752InteriorBandSieve(ShortData|SetsData|ColData|BinsData)([0-9]*)',name)
        if not match:continue
        module,num=match.groups()
        data=(Path(__file__).resolve().parents[3]/'src'/(name+'.lean')).read_bytes()
        assert sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==h
        text=clean(data.decode())
        assert len(text.encode())==int(after)
        assert cut[name]==[int(size),int(size),int(decls),0,1,int(after),int(after)],name
        if module=='ColData':
            key='CS'
            items=re.findall(r'def [KW]\w+ : (?:KT CKey Profile|AT) :=\s*([^\n]+)',text)
        elif module=='BinsData':
            key='bins'
            items=[text.split('def rows : Rows :=')[1].split('theorem')[0].strip()]
            rows=literal_eval(items[0])
            for flag in range(2):
                words[flag].extend(pack(int(num),rows,flag))
            stats[key].update(cols=sum(len({c for low,p in r for c,v in p}) for m,e,r in rows),keys=len(rows),lows=sum(len(r) for m,e,r in rows),
                              pairs=sum(len(p) for m,e,r in rows for low,p in r))
        else:
            key='SS'
            items=[x.split('theorem')[0].strip() for x in re.split(r'def sl\d+ : List \(List Nat\) :=',text)[1:]] if module=='ShortData' else [
                x.split(':=',1)[1].split('noncomputable def')[0].split('theorem')[0].strip()
                for x in re.split(r'noncomputable def L\d+ :',text)[1:]]
            for expr in items:assert isinstance(literal_eval(expr),list)
        assert items,name
        stats[key].update(files=1,expressions=len(items),before=int(size),after=int(after),payload=sum(len(x.encode()) for x in items))
    for key,c in stats.items():
        print(key,sorted(c.items()))
    for w in words:
        assert len(set(int(z,16)%4096 for z in w))==len(w)
        print(len(w),sum(len(x)+2 for x in w),max(map(len,w)),sha256(' '.join(w).encode()).hexdigest())
if __name__=='__main__':
    main()
