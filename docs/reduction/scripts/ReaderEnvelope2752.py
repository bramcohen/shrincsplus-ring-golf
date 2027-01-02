"""Regenerate valT using a small set of selector powers per row."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderSelector2752 import survivor, evaluate, rows, block
from generators.CandidateProduct import polynomial

def audit():
    banks={s:survivor(s) for s in (0,1,2,4,5)}
    counts=Counter()
    digest=sha256()
    suffixes={}
    words=sha256()
    records={}
    for u,loads in [(16,range(9,28)),(32,range(12,26))]:
        for q in loads:
            tag=f'{q}_{u}'
            suffix='Table' if q>=22 else ''
            src=subprocess.check_output(['git','show',
                f'6263f64d0:src/ProductScalar{tag}Cuts2752{suffix}.lean'],text=True)
            vals=evaluate(src.split('def valT_'+tag,1)[1].split('theorem',1)[0],q)
            nxt=vals[11*(q+1):] if u==16 else suffixes[q]
            if u==16:
                assert nxt[4:]==[1<<244]*(q-3)
                counts['seedHex']+=sum(len(hex(v)) for v in nxt[:4])
            generated=[nxt] if u==16 else []
            for b in reversed(range(11 if u==16 else 5)):
                sh,rate=block(b,u)
                p,d=rate.numerator,rate.denominator
                if not b:
                    d=u-1
                r=rows.SHAPES[sh][1]
                out=[]
                tags=0
                for k in range(q+1):
                    n=q-k
                    terms=[]
                    for m in range(n+1 if sh else 1):
                        terms.append([a*(32768*r)**(n-m)*12321**(k+m-i)*10000**(q-k-m+i)
                                      for i,a in enumerate(banks[sh][k,m])])
                    def trial(w):
                        weights=polynomial(w,100*d,400*d,n-w,111*d,111*p)
                        result=[0]*(q+1)
                        for v,row in zip(weights,terms):
                            for i,x in enumerate(row):
                                result[i]+=v*x
                        return result
                    cols=list(zip(*(trial(w) for w in range(n+1))))
                    choices=sorted({c.index(max(c)) for c in cols if max(c)})
                    restricted=[trial(w) for w in choices]
                    best=[max([0]+[row[i] for row in restricted]) for i in range(q+1)]
                    assert best==list(map(max,cols))
                    den=r*(16*r)**k*(32768*r)**n*10000**q*(111*d)**n
                    out.append((sum(a*v for a,v in zip(best,nxt))+den-1)//den)
                    counts[len(choices)]+=1
                    counts.update(rows=1,bits=n+1,trials=len(choices),
                                  mult=len(choices)*sum(map(len,terms)),
                                  poly=len(choices)*n*(n+3)//2)
                    mask=sum(1<<w for w in choices)
                    assert mask < 1<<(n+1)
                    tags+=mask<<(k*(2*q+3-k)//2)
                    counts['entries']+=sum(map(len,terms))
                    counts['final']+=q+1
                    digest.update(f'{tag} {b} {k} {mask:x} {out[-1]:x}\n'.encode())
                counts['tagHex']+=len(hex(tags))
                generated.append(out)
                assert out==vals[b*(q+1):(b+1)*(q+1)],(tag,b)
                if u==16 and b==5:
                    suffixes[q]=out
                nxt=out
            for b,seq in enumerate(reversed(generated)):
                w=max(1,max(seq).bit_length())
                word=sum(v<<(i*w) for i,v in enumerate(seq))
                counts['wordHex']+=len(hex(word))
                records[tag,b]=(f'{tag} {b} {w} {word:x}\n'.encode())
    for key in sorted(records):
        words.update(records[key])
    assert words.hexdigest()=='e6447ad48cbec1ad303d3ca41ff55cdc9406e519c614d30a760a502abfaa9d00'
    print(words.hexdigest())
    print(counts,digest.hexdigest())

if __name__=='__main__':
    audit()
