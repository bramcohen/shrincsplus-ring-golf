"""Small-load end-to-end integer check of the batched backward recurrence.
Inputs are emitted by PrefixProofStates, PrefixProofLow and NativeBatch.
No floating-point arithmetic is used after receiving the candidate cutoffs.
"""
import sys,csv,math
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from Uniform2754ChainOrderedProofNativeFine import weight

def key(r):
    return (r['kind'],*(int(r[f]) for f in ('i','k','x','y','z','tag')))

def price(n,root):
    tables={};rad={}
    for line in (root/f'rates{n}').read_text().splitlines():
        b,R,k,e,l,i,o,t,*co=map(int,line.split())
        rad[b]=R
        for s,value in enumerate(co):
            if value:tables.setdefault((b,k,e,l,i),[]).append((o,t,s,value))
    mass=defaultdict(dict);states=defaultdict(dict);end=defaultdict(dict)
    for r in csv.DictReader(open(root/'mass.csv')):
        mass[int(r['width']),int(r['q']),int(r['b'])][key(r)]=float(r['mass'])
        if int(r['q'])==n:
            states[int(r['width']),int(r['b'])][key(r)]=int(r['cut'])
    for r in csv.DictReader(open(f'Uniform2754ChainOrderedProofNativeQ{n}Page.csv')):
        end[int(r['width']),int(r['p'])][key(r)]=int(r['numerator'])
    out=[]
    for u in [16,32,64]:
        def block(b):return 0 if b==0 else 1+(u//16).bit_length()-1 if b==1 else 4 if b<8 else 5
        def step(b,after,pad):
            m=block(b)
            D=[4096*(u-1)]*3+[8192*(u-1),131072*(u-1)]+[4096]*6
            d=D[b];num=[0,u,u,2*u-1,32*u-31][b] if b<5 else 1
            scale=d**n*4*(16*rad[m])**(n+1)
            def row(state,cut):
                kind,i,k,x,y,z,tag=state
                payment=0
                for pool in [False,True]:
                    if not pool and not cut:continue
                    if pool and cut>n-k:continue
                    r=x+y+z
                    if pool:
                        recent=[(4,4)]*min(r,2)+[(1,1)]*max(r-2,0)
                    else:
                        ty=tag//3%3;tz=tag//9
                        recent=[(4,4) if ty and not h else (0,1) for h in range(y)]
                        recent+=[(4,1) if tz and not h else (1,1) for h in range(z)]
                    weights=[(a*d//2048,c*d//2048) for a,c in recent]+[(num,num)]*(n-k-r)
                    terms={(0,0):1}
                    for a,c in weights:
                        for (e,l),v in list(terms.items()):
                            if a:terms[e+1,l]=terms.get((e+1,l),0)+a*v
                            if c:terms[e,l+1]=terms.get((e,l+1),0)+c*v
                    for (e,l),v in terms.items():
                        if (e+l>=cut)!=pool:continue
                        j=k+e+l
                        value=0
                        for o,t,s,amount in tables.get((m,k,e,l,i),()):
                            if pool:to=('other',o,s,min(n-s,r+j-s),0,0,0)
                            else:
                                rem=min(y,n-x-j)
                                to=('kept',o,s,j-s,x,rem,2*bool(t)+3*(tag%3)+9*(tag//3%3 if rem else 0))
                            if to not in after:raise ValueError((n,u,b,state,cut,(e,l),to,amount))
                            value+=amount*after[to]
                        payment+=value*v*d**(n-e-l)*(16*rad[m])**(n-j)
                return (payment+scale-1)//scale+pad
            result={key:row(key,c) for key,c in states[u,b].items()}
            def val(table,l):
                return sum(val*mass[u,n,l][key] for key,val in table.items())
            av=val(after,b+1)
            if av and abs(val(result,b)/av-1)>1e-6:print('diff',n,u,b,val(result,b)/av)
            return result
        combined=defaultdict(int)
        for p in range(32,44):
            col=end[u,p]
            frac=sum(v*mass[u,n,p//4][key] for key,v in col.items())/(4096**n*4*(16*rad[5])**(n+1)*2**72*2048**n)
            if p==32:total=0.
            total+=frac*float(weight(u,n))
            assert set(col)==set(states[u,p//4])
            for b in reversed(range(8,p//4)):col=step(b,col,0)
            for s,v in col.items():combined[s]+=v
        col=dict(combined)
        for b in reversed(range(8)):col=step(b,col,12)
        scalar=sum(math.comb(n,k)*(u-1)**(n-k)*col['kept',0,k,0,0,0,0] for k in range(n+1))
        denominator=u**n*4096**n*4*(16*rad[5])**(n+1)*2**72*2048**n
        weighted=Fraction(scalar,denominator)*weight(u,n)
        print(n,u,total,float(weighted),flush=True)
        out.append((n,u,scalar,denominator,weighted))
    return out
if __name__=='__main__':
    for q in sys.argv[2:]:price(int(q),Path(sys.argv[1]))

