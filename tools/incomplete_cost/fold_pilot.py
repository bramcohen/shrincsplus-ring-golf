#!/usr/bin/env python3
"""Sizing and looseness pilot for the Incomplete suffix fold (cuts 32 and 28) at one load.

    fold_pilot.py SRC_DIR WORK_DIR Q POLICY

SRC_DIR holds the private sources this script reads and executes: pack_join_round_suffix.py
(the slot polynomials; its definitions are executed, not copied here), deep_shapes.py,
UniformSum.json and alias29_virtual.csv. WORK_DIR holds `rank` and `up` from build_pilot.py and
receives the word tables W32, W28 (kept if already present, so group_words.py can supply merged
ones) and the fold outputs out_POLICY_Q_32.bin and out_POLICY_Q_28.bin, which have the format
of the data28 files read by pack_join_incomp.py.

POLICY selects how a slot polynomial is chosen at each node of the recursion over width classes:
    greedy  the source: one of three upper bounds by a floating-point score
    rat     the same rule with the score in exact rationals
    full    always the full ordered enumeration
    frac    the fractional rule at the top node (a one-name polynomial), else the grant one

It prints the monomial count, the counters of build_pilot.py, the number of states of each
output vector, and a proxy for the unmarked rate at a = 0, 4, 8. Numerical estimates only.
"""
import sys,json,struct,subprocess,time,math,csv
from fractions import Fraction as F
from itertools import product
from pathlib import Path
if len(sys.argv)!=5:sys.exit(__doc__)
src=Path(sys.argv[1]);here=Path(sys.argv[2]).resolve();q=int(sys.argv[3]);policy=sys.argv[4]
def up(x):
    z=float(x)
    return z if z>=x else math.nextafter(z,math.inf)
sys.path.insert(0,str(src))
from deep_shapes import cap
text=(src/'pack_join_round_suffix.py').read_text()
body=text.split("from deep_shapes import cap\n")[1].split("def compile_cpp")[0]
body=body.replace("open('alias29_virtual.csv')","open(src/'alias29_virtual.csv')")
ns=dict(F=F,up=up,cap=cap,struct=struct,csv=csv,src=src,d=here,
        cache=__import__('functools').cache,factorial=math.factorial)
exec(body,ns)
if policy=='frac':
    S=ns['S'];one=ns['one']
    def solve(weights,v,L,penalty):
        if v<=0:return one,1.
        if not weights or weights[0][0]*L<v:return {},0.
        unit={}
        for x,a,l,u in weights:
            dd=min(v,x)
            ns['add'](unit,{(1,0,u):-((-a*dd*S)//v),(1,1,u):-((-l*dd*(S>>11))//v)})
        # exact rational score, same formula as the source's float score
        c=sum(F(t,S)*(penalty if l else F(11,1000) if e else F(17,1000))for (_,l,e),t in unit.items())
        if c<1:return unit,float(c)
        return one,1.
    ns['solve']=ns['cache'](solve)
if policy in('full','rat'):
    S=ns['S'];one=ns['one'];add=ns['add'];times=ns['times'];row=ns['row']
    def solve(weights,v,L,penalty):
        if v<=0:return one,F(1)
        if not weights or weights[0][0]*L<v:return {},F(0)
        w,n,r,e=weights[0]
        value=n*(F(11,1000) if e else F(17,1000))+F(r,2048)*penalty
        full={};f=F(0)
        for m in range(min(L,(v+w-1)//w)+1):
            nxt,z=solve(weights[1:],v-w*m,L-m,penalty)
            add(full,times(row(n,r,e,m),nxt))
            f+=z*value**m/math.factorial(m)
        if policy=='full':return full,min(f,F(1))
        unit={}
        for x,a,l,u in weights:
            dd=min(v,x)
            add(unit,{(1,0,u):-((-a*dd*S)//v),(1,1,u):-((-l*dd*(S>>11))//v)})
        c=sum(F(t,S)*(penalty if l else F(11,1000) if e else F(17,1000))for (_,l,e),t in unit.items())
        if c<min(f,1):return unit,c
        if f>1:return one,F(1)
        return full,f
    ns['solve']=ns['cache'](solve)
def specs():
    dd=json.loads((src/'UniformSum.json').read_text());out=[]
    for k in ['top','second']:
        c,t,w=dd[k];out.append((tuple(c),t,tuple(w)))
    for c,t,r in dd['middle']:
        n=sum(sum(x)==t for x in product(range(c+1),repeat=4))
        out.append(((c,)*4,t,tuple((i+1)*r//n-i*r//n for i in range(n))))
    return out
def wordfile(b):
    dst=here/f'W{b}'
    if dst.exists():return dst
    caps,s,w=specs()[b//4]
    words=[v for v in product(*(range(x+1)for x in caps))if sum(v)==s]
    assert len(words)==len(w);mass=sum(w);data=[str(len(words))]
    for a,v in zip(words,w):
        x=[0]*16
        for c,f in zip(words,w):x[sum((r>t)<<j for j,(r,t)in enumerate(zip(a,c)))]+=f
        data.append(' '.join(up(F(y,mass)).hex()for y in (v,*x)))
    t=time.time()
    with dst.open('wb')as f:subprocess.run([here/'rank'],input=('\n'.join(data)+'\n').encode(),stdout=f,check=True)
    print('word table',b,len(words),'words',round(time.time()-t,1),'s',flush=True)
    return dst
t0=time.time()
stream=bytearray()
z=[0.]*900
for r in csv.DictReader(open(src/'alias29_virtual.csv')):
    z[int(r['k'])*30+int(r['h'])]=up(F(int(r['numerator']),int(r['denominator'])))
stream+=struct.pack('<900d',*z)
nmon=0
for b in (32,28):
    stream+=wordfile(b).read_bytes()
    for fee in (3,8,15):
        for mode in range(2):
            for i in range(1,5):
                for p in range(q+2):
                    data=ns['slot'](mode,i,b+i,q,p,fee)
                    stream+=struct.pack('<i',len(data));nmon+=len(data)
                    for (j,l,e),v in data.items():stream+=struct.pack('<iii4xd',j,l,e,ns['rounded'](v))
print('slot polynomials',policy,'monomials',nmon,round(time.time()-t0,1),'s',flush=True)
tag=f'out_{policy}_'
t=time.time()
p=subprocess.run(['/usr/bin/time','-l',here/'up',str(q),tag],input=bytes(stream),capture_output=True,cwd=here)
print(p.stdout.decode().strip());print([l.strip() for l in p.stderr.decode().splitlines() if 'maximum resident' in l or 'real' in l])
print('fold wall',round(time.time()-t,1),'s')

N=30
for b in (32,28):
    raw=(here/f'{tag}{q}_{b}.bin').read_bytes();wave={};cnt=0
    for o in range(0,len(raw),16):
        idx,w=struct.unpack('<qd',raw[o:o+16]);key=[]
        for _ in range(5):idx,r=divmod(idx,N);key.append(r)
        d_,v_,u_,a_,k_=key;cnt+=1
        kk=(k_+a_,u_+v_+d_);wave[kk]=wave.get(kk,0)+F(w)/math.factorial(k_)
    R=[float(sum(v*2**(i*a+j*max(0,a-4))*F(math.perm(q,i+j),2**(11*(i+j))) for (i,j),v in wave.items() if i+j<=q)) for a in (0,4,8)]
    print('PROXY',policy,q,b,'states',cnt,'R(a=0,4,8)',R)
