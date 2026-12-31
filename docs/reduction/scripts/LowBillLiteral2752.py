"""Static source screen for long literals sharing the same low 64 bits."""
from pathlib import Path
from collections import defaultdict,Counter
from subprocess import check_output
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
import LowBillDimensions2752 as D

def inventory():
    for rev,groups in [
      (D.MAIN,[('4.1','Retain|Uniform2752Retain'),('4.2','Uniform2752WalkGuard'),
        ('5.1','Uniform2752InteriorBandSieve'),('5.2','Uniform2752Interior(?!BandSieve)'),
        ('6.1','LateDirect'),('6.2','Uniform2754(ChainLateProof|LateProduct)'),
        ('6.3','Uniform2752LatePort|LowBalance2752|Uniform2752LocalFourHM1'),
        ('area','Uniform2754IncompleteArea'),('alphabet','Alias29Alphabet')]),
      (D.HISTORY,[('5.3','Uniform2752Interior(Param|History)')]),
      (D.SOURCE,[('4.2','Source')])]:
        rows=[]
        for f in D.git('ls-tree','--name-only',rev+':src').splitlines():
            if f.endswith('.lean'):
                for g,pattern in groups:
                    if re.match(pattern,f):
                        rows.append((g,f[:-5]))
                        break
        names=''.join(f'{rev}:src/{n}.lean\n' for _,n in rows).encode()
        stream=check_output(['git','cat-file','--batch'],cwd=D.ROOT,input=names)
        pos=0
        for g,n in rows:
            end=stream.index(b'\n',pos)
            length=int(stream[pos:end].split()[-1])
            pos=end+1
            yield g,n,stream[pos:pos+length].decode()
            pos+=length+1
        assert pos==len(stream)

def summary(a):
    big=set(a)
    c=Counter(k&((1<<64)-1) for k in big)
    return len(a),len(big),sum(v>1 for v in c.values()),max(c.values(),default=0),c[0],c[(1<<64)-1],sum(v*(v-1)//2 for v in c.values())
def main():
    fam=defaultdict(list)
    cnt=Counter()
    root=[]
    files=[]
    dec=[]
    powers=defaultdict(set)
    per=[]
    taggedall=[]
    for g,n,s in inventory():
        if n.startswith(("Uniform2754LateProduct","LateDirect")):
            chunks=re.split(r'(?m)^(?:noncomputable |private )?(?:def|theorem|lemma) (\w+)',s)
            for name,piece in zip(chunks[1::2],chunks[2::2]):
                vals=[int(x,16) for x in re.findall(r'(?<!\w)0[xX][0-9a-fA-F_]+',piece)]
                b=summary([x for x in vals if x.bit_length()>64])
                if b[-1] or n=='LateDirectTables':
                    per.append((b[-1],n,name,b))
                if n=='Uniform2754LateProductData' and name=='factors':
                    parts=[(x//(x&-x),(x&-x).bit_length()-1) if x else (0,0) for x in vals]
                    assert all((a<<b)==x for x,(a,b) in zip(vals,parts))
                    print('odd',len(vals),*summary([a for a,b in parts if a.bit_length()>64]),'delta',sum(len(f'({hex(a)} <<< {b})')-len(hex(x)) for (a,b),x in zip(parts,vals)))
                if n=='LateDirectTables':
                    assert len(vals)<1024
                    tagged=[x*1024+i+len(taggedall)+1 for i,x in enumerate(vals)]
                    taggedall.extend(tagged)
                    assert len(taggedall)<1024 and not summary(taggedall)[-1]
                    print("original",name,*b)
                    assert not summary(tagged)[-1] and all(x==z>>10 for x,z in zip(vals,tagged))
                    print("tagged",name,len(vals),sum(len(hex(y))-len(hex(x)) for x,y in zip(vals,tagged)))
        cnt[g]+=1
        # Lexical candidates, comments and strings included for a conservative screen.
        a=[int(x.replace('_',''),16) for x in re.findall(r'(?<!\w)0[xX][0-9a-fA-F_]+',s)]
        a=[x for x in a if x.bit_length()>64]
        dec.extend(v for v in (int(x.replace('_','')) for x in re.findall(r'(?<!\w)[0-9][0-9_]{19,}(?!\w)',s) if len(x)<4300) if v.bit_length()>64)
        fam[g]+=a
        if g[0] in '456':root+=a
        b=summary(a)
        files.append((b[-1],n,b))
        for i in re.findall(r'\b2\s*\^\s*(\d+)\s*\)?\s*-\s*1\b',s):
            if int(i)>=64:powers[g].add(int(i))
    for g,a in sorted(fam.items()):
        print(g,cnt[g],*summary(a),'mask exponents',len(powers[g]))
    print('main groups',*summary(root))
    print('decimal incl extras',*summary(dec))
    for p,n,k,b in sorted(per,reverse=True)[:10]:
        print("decl",n,k,*b)
    for p,n,b in sorted(files,reverse=True)[:15]:
        print(n,*b)
    for _,n,b in files:
        if re.search('Sieve(ShortData|SetsData[13])$|RetainedFrontAgg0$|LateDirect(Pool[45]|Tables)$|Alias29Alphabet',n):
            print('target',n,*b)
if __name__=='__main__':
    main()
