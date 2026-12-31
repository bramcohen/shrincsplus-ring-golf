"""Read queue C, S projection, historical H. Arguments: census folder, lead-build, ProductTrades stdout."""
from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import sys,re
s,b,report=map(Path,sys.argv[1:])
p=b/'buildq/builds/P-20261230T032701-primary-capsplit3'
def lines(file,skip=0):
    data=file.read_bytes()
    print(file.name,sha256(data).hexdigest())
    return data.decode().splitlines()[skip:]
G={m:set(d.split()) for m,d in (r.split('\t') for r in lines(s/'projection/graph.tsv'))}
C={}
P='Uniform2752FinalPProduct'
for line in lines(b/'reports/capsplit3_costs.tsv',1):
    m,r,peak,ok=line.split()
    data=(p/(m+'.log')).read_text()
    a=re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',data)
    if a:
        t,u,k=map(float,a[-1])
        C[m]=(t,u,k)
    else: print('missing',m)
H={m:tuple(map(float,(t,u,k))) for g,m,t,u,k in (r.split() for r in lines(s/'cpu'))}
def summary(k,R):
    vals=[sum(v) for v in zip(*R.values())]
    if vals:print(k,len(R),*(round(x,2) for x in vals+[sum(vals[1:])]))
def part(R,ms):return {m:R[m] for m in ms if m in R}
summary('full',C)
summary('in S',part(C,G))
summary('H',H)
summary('common',part(H,C))
summary('H in S',part(H,G))
summary('C product in S',{m:v for m,v in C.items() if m in G and m.startswith(P)})
print('C not S',sorted(m for m in C if m.startswith(P) and m not in G)[:15])
def key(m):
    h=re.match(r'(?:Uniform2752FinalPProductCell|ProductScalar)(\d+)_(16|32)(?!\d)',m)
    return tuple(map(int,h.groups())) if h else None
prune={(6,16),(9,32),(7,16),(10,32),(26,32),(11,32),(8,16)}
def cpu(v):return v[1]+v[2]
allg={m:v for m,v in C.items() if m.startswith(P) and 'ScalarCellsC' not in m}
def cells(R):
    c=defaultdict(float)
    for m,v in R.items():
        if key(m): c[key(m)]+=cpu(v)
    return c
def best(R):
    return sorted(cells(R),key=lambda k:-cells(R)[k])[:7]
B=best(allg)
print('relax',B)
A={m:v for m,v in allg.items() if key(m) not in prune}
summary('G1 trimmed',A)
summary('G1 optimistic', {m:v for m,v in allg.items() if key(m) not in B})
summary('G1 cells', {m:v for m,v in A.items() if key(m)})
print('cells',len(cells(A)),sorted((round(v,1),k) for k,v in cells(A).items())[::-1][:12])
print('rest', sorted(((round(cpu(v),2),m) for m,v in A.items() if not key(m)),reverse=True)[:10])
for m in sorted(A,key=lambda m:-cpu(A[m]))[:20]:
    t,u,k=A[m]
    print(m[len(P):],t,u,k,round(u+k,2))
from itertools import combinations,product
from decimal import Decimal as D
r=lines(report)
limits=list(map(D,r[0].split()[1:]))
diff={}
for line in r[3:43]:
    q,w,a,x,y,*z=line.split()
    diff[int(q),int(w)]=tuple(map(D,z[:3]))
def total(keys):return tuple(sum(diff[k][i] for k in keys) for i in range(3))
assert set(diff)^set(cells(allg))=={(6,16)}
chosen=set(diff)-prune
def subsets(S):
    for n in range(len(S)+1):
        if S==chosen and sum(sorted(diff[k][2] for k in S)[:n])+total(prune)[2]>limits[2]+D('0.00001'):break
        yield from combinations(sorted(S),n)
cost=cells(allg)
feasible=[]
for x,y in product(subsets(chosen),subsets(prune)):
    margin=[u-v for u,v in zip(limits,total(x+y))]
    assert min(map(abs,margin))>D('0.000001')
    if min(margin)>=0:feasible.append((sum(cost[k] for k in x)-sum(cost[k] for k in y),x,y))
print(len(feasible),max(feasible),max(k for k in feasible if k[1]))
assert len(feasible)==387
groups=defaultdict(dict)
for m,v in A.items():
    n=m[len(P):]
    k=('guard' if 'StepG' in n or 'GBank' in n or n.startswith('Cell7_32StepC') or n.startswith('Cell8_32StepC') else 'steps' if key(m) else 'scalar' if n.startswith('Scalar') else 'low' if n.startswith(('FullLow','EBank')) else 'other')
    groups[k][m]=v
for k,v in groups.items():summary(k,v)
for g in range(1,10):
    summary('H'+str(g),part(H,[r.split()[1] for r in (s/'cpu').read_text().splitlines() if r.startswith(str(g)+'.')]))
print('missing C cost at 6/16',sum(cpu(v) for m,v in H.items() if key(m)==(6,16)))
assert not set(H)&set(C)
assert max(feasible)[0]==0
summary('extra V', {m:v for m,v in H.items() if m.startswith('Verifier')})
summary('remaining C', {m:v for m,v in C.items() if m in G and not m.startswith(P)})
assert len(C)==846 and len(A)==589 and len(H)==654
from fractions import Fraction as Q
options=[]
for sweep,gain in [(5284316,0),(5284316,123),(5285354,394),(5294647,582),(5335126,703),(5386398,748),(5801368,840),(7157859,896),(5273422,803),(5324731,811)]:
    for ds,cs in [(0,0),(1547711,60)]:
        for dc,cc in [(0,0),(742482,48),(1320238,67)]:
            price=Q(109*4002,4379)+Q(sweep+388974387+9278169+236771465+3+ds+dc,2**20)
            if price<=Q(71358,100):
                options.append((gain+1170+cs+cc,sweep,ds,dc,float(price)))
print('heavy',sorted(options,reverse=True)[:4])
heavy=13760-max(options)[0]
v=798.36-460.8-120.11/81-3.61
print('V',v)
# Measured and proxy worker seconds, before missing work.
old=round(sum(cpu(v) for v in A.values()),2)
print('ideal overrun G1',old/2-36000)
model=old+heavy+2694.082932+3920-42.53485+6000+5040+v
print('principal partial',model,model/2,model/2-36000)
print('all other work free G1 budget',72000-(model-old))
print('no system G1',model-5534.65)
print('V9,E,M,D8,S',model+46.08-8*120.11/81+12.9662+5040+42.53485-13.65260)
print('with H3 H7 etc',model+191.39+2618.69+2100.16-1940.61)
print('cell user',sum(v[1] for m,v in A.items() if key(m)))

# Second partition by top-level action. Non-guard cells here include Defs and Data.
g=[m for m in A if m.endswith('StepG')]
summary('StepG',part(A,g))
summary('other cells',part(A,[m for m in A if key(m) and m not in g]))
summary('H remaining',part(H,[m for m in H if not key(m) and not m.startswith('Verifier')]))
print('combined relief',round((model-72000)/sum(v[1] for m,v in A.items() if key(m)),6))
print('nonzero fees',[(k,round(sum(cpu(v) for v in groups[k].values()),2)) for k in groups])
print('drop both cuts',max(z for z in options if z[2]==0 and z[3]==0))
print('guard ranks',sum(1 for k in range(9) for x in range(10-k) for h in range(10-k-x) for w in range(10-k-x-h)))
print('supported guard',len(g)*2001*49,len({key(m)[0] for m in g})*714*49)

fingerprint=sha256(''.join(m+' '+str(C[m])+'\n' for m in sorted(C)).encode()).hexdigest()
assert fingerprint=='c4474118530711cb73fb845b905a4dbec386041bbd07012d7703552993117789'
assert all(key(m)[0]>=9 for m in g)
print('G1 redesign targets',.6*53282.96,.6*16763.23,.5*5772.81,.3*5534.65)
print('table')
for m in sorted(A,key=lambda m:-cpu(A[m]))[:20]:
    t,u,k=A[m]
    print(f'| {m[len(P):]} | {u:.2f} | {k:.2f} | {u+k:.2f} | {t:.2f} |')
