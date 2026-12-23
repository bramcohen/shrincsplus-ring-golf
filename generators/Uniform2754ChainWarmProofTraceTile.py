from Uniform2754ChainWarmProofRank import hist
from pathlib import Path
import sys
def book(u,b,p):
    s=f'def book{u}_{b}_{p} : Book\n'
    for j in range(16):
        rows=hist(u,b,p,j)
        r=sum(d<<(120*i+20*h) for i,(_,v) in enumerate(rows) for h,d in enumerate(v))
        f=sum(f<<(11*i) for i,(f,_) in enumerate(rows))
        s+=f'  | {j if j<15 else "_"} => ⟨{hex(r)}, {hex(f)}, {len(rows)}⟩\n'
    return s
profs=[(16,1),(32,1),(64,1),(16,7),(16,8)]
def books():
    s='import Uniform2754ChainWarmProofTraceCore\nnamespace WarmCore\n'
    for u,b in profs:
        for p in ([1]if b==8 else[0,2]):s+=book(u,b,p)
    Path('Uniform2754ChainWarmProofTraceBooks.lean').write_text(s)
def source(u,b):
    return ('init' if b==1 else 'check' if b==7 else 'last')+' '+' '.join(f'book{u}_{b}_{p}' for p in ([1]if b==8 else[0,2]))
def rows():
    for line in Path('/tmp/warm28compressed/columns').open():
        u,b,q,n,t,x=line.split()
        yield (int(u),int(b),int(q),int(n),int(t),int(x,16))
def run(size):
    s='import Uniform2754ChainWarmProofTraceBooks\nnamespace WarmCore\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 32768\n'
    ls=[r for r in rows() if r[1]==7 and r[2]==28][190:][:size]
    for i,(u,b,q,n,t,x) in enumerate(ls):
        s+=f'def hit{i} := {source(u,b)} {hex(x)} {q} {q-n} {n-t} {t}\n'
    s+='theorem ok : ('+' && '.join(f'hit{i}'for i in range(size))+') = true := by decide +kernel\n#print axioms ok\n'
    Path(__file__).with_suffix('.lean').write_text(s)
if __name__=='__main__':books();run(int(sys.argv[1]))
