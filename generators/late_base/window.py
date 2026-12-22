"""Generate center-count certificates for the projected tariff."""
from pathlib import Path
from collections import Counter
from functools import cache
from itertools import product
from math import factorial
import ast
import re

P=2049
step=lambda x,u:(2*x+u)%P
def kid(x):return (1<<step(x,0)) | (1<<step(x,1))
KID=[kid(i) for i in range(P)]
def ends(x,u,v):
    return step(x,u),step(x,1-u),step(step(x,u),v),step(step(x,u),1-v)
def flags(h,w):
    m,o,l,s=h
    M,O,L,S=w
    return (l==S,s==S,l==L,s==L,m==O,o==O,
            bool((KID[m]>>step(O,0))&1),bool((KID[m]>>step(O,1))&1))
def code(h,w):
    f=flags(h,w)
    return f if any(f) else ()
weights=ast.literal_eval(re.search(r'def weights12 : List Nat := (\[.*?\])',
                     Path('Alias29ContactsRanks.lean').read_text())[1])
GUARD=[]
for i,v in enumerate(weights):
    a,b=divmod(i+(i>=153),14)
    if v:GUARD.append(((a,b,22-a-b),v))
assert sum(w for _,w in GUARD)==255
@cache
def single_guard(f):
    a,b,c,d,e,g,h,i=f
    out=[]
    for (x,y,z),mult in GUARD:
        row=Counter()
        for (r,s,t),w in GUARD:
            R=e or (g and x<=r)
            S=a or (b and y<=s)
            T=(c and z<=t) or (d and s==13 and z==0)
            row[int(S)+2*int(T)+4*int(R or h)+8*int(R or i)]+=w
        out.append(tuple(row.items()))
    return out

def repair(x,u,y):
    out=0
    for b,c in product(range(2),repeat=2):
        z=step(y,b)
        if KID[x]>>z&1 or KID[step(x,u)]>>step(z,c)&1:
            out|=1<<(4+2*b+c)
    return out
@cache
def cuts(need,possible):
    if need==0:return ((),)
    seq=[]
    def visit(S,U,m):
        if U & need == need:
            seq.append(S)
            return
        for j in range(m,len(possible)):
            x=possible[j]
            if not (x & need & ~U):continue
            if not all(a & need & ~(x | combine(S[:i]+S[i+1:]))for i,a in enumerate(S)):continue
            visit(S+(x,),U|x,j+1)
    def combine(S):
        a=0
        for x in S:a|=x
        return a
    visit((),0,0)
    return tuple(seq)

@cache
def family(both,sign=1):
    # Off-center terms in the joint omit the direct visit exactly as bank().
    full=255 if both else 15
    M=[[0]*9 for _ in range(29)]
    for u,v in product(range(2),repeat=2):
        target=ends(0,u,v)
        features=[]
        for x in range(2049):
            if both and x==sign%2049:continue
            for a,b in product(range(2),repeat=2):
                f=code(ends(x,a,b),target)
                r=repair(x,a,sign%2049) if both else 0
                if f or r:features.append((x,f,r))
        for z,(_,w)in enumerate(GUARD):
            center,off=Counter(),Counter()
            for x,f,r in features:
                for g,n in (single_guard(f)[z] if f else [(0,255)]):
                    (center if x==0 else off)[g|r]+=n
            assert sum(center.values())==1020
            possible=tuple(sorted(m for m in off if m and off[m]))
            tables={}
            dist={full:1}
            for j in range(29):
                nxt=Counter()
                for d,n in dist.items():
                    if d not in tables:
                        row=Counter()
                        for S in cuts(d,possible):
                            mass=factorial(len(S))*w
                            for x in S:mass*=off[x]
                            row[len(S)]+=mass
                        tables[d]=row
                    for k,x in tables[d].items():M[j][k]+=x*n
                    for x,y in center.items():nxt[d&~x]+=n*y
                dist=nxt
    return tuple(tuple(row)for row in M)

def transform(both,sign=1):
    full=255 if both else 15
    R=[Counter()for k in range(9)]
    for u,v in product(range(2),repeat=2):
        target=ends(0,u,v)
        features=[]
        for x in range(2049):
            if both and x==sign%2049:continue
            for a,b in product(range(2),repeat=2):
                f=code(ends(x,a,b),target)
                r=repair(x,a,sign%2049) if both else 0
                if f or r:features.append((x,f,r))
        for z,(_,w)in enumerate(GUARD):
            center,off=Counter(),Counter()
            for x,f,r in features:
                for g,n in (single_guard(f)[z] if f else [(0,255)]):
                    (center if x==0 else off)[g|r]+=n
            assert sum(center.values())==1020
            possible=tuple(sorted(m for m in off if m and off[m]))
            deficits={full}
            for c,n in center.items():
                if n: deficits|={d&~c for d in deficits}
            values={}
            for d in sorted(deficits):
                K=Counter()
                for S in cuts(d,possible):
                    k=len(S)
                    mass=w*factorial(k)
                    for x in S:mass*=off[x]
                    K[k]+=mass
                for a,b in values.items():
                    if a & d==a:K.subtract(b)
                values[d]=K
                power=sum(n for mask,n in center.items() if not mask&d)
                for k,n in K.items():R[k][power]+=n
    return tuple(tuple(sorted((k,v)for k,v in col.items() if v))for col in R)

def generate():
    pre='''import Uniform2754ChainCompactWindowMinimal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal.Bank
set_option maxHeartbeats 6400000
set_option maxRecDepth 32000
set_option Elab.async false
abbrev Row := List (ℕ × ℤ)
def power (z : ℕ) : Row → ℤ
  | [] => 0
  | (x,n)::tail => n*(x:ℤ)^z + power z tail
def check (r : Row) (a : List ℕ) : Bool :=
  (List.range 29).all fun z => power z r == (a[z]?.getD 0 : ℤ)
theorem ready {r : Row} {a : List ℕ} (pass : check r a = true) (z : ℕ) (h : z≤28) :
    power z r = ↑(a[z]?.getD 0) := by
  exact eq_of_beq ((List.all_eq_true.mp pass) _ (List.mem_range.mpr (by omega)))
'''
    out=[pre]
    for b,name in ((False,'guard'),(True,'joint')):
        table=transform(b)
        if b:assert table==transform(b,-1)
        for k,row in enumerate(table):
            values=[r[k]for r in family(b)]
            assert all(sum(v*a**z for a,v in row)==x for z,x in enumerate(values))
            out.append(f'def {name}{k} : Row := ['+',\n  '.join('(%d,%d)'%(x,n)for x,n in row)+']\n')
            out.append(f'def {name}N{k} : List ℕ := ['+',\n  '.join(hex(v)for v in values)+']\n')
            out.append(f'theorem {name}OK{k} : check {name}{k} {name}N{k} = true := by decide +kernel\n')
        out.append(f'def {name} (k : ℕ) : Row := match k with\n'+''.join(f'  | {k} => {name}{k}\n'for k in range(9))+'  | _ => []\n')
        out.append(f'def {name}N (k : ℕ) : List ℕ := match k with\n'+''.join(f'  | {k} => {name}N{k}\n'for k in range(9))+'  | _ => []\n')
        out.append(f'theorem {name}Valid (k z : ℕ) (hk : k≤8) (hz : z≤28) : power z ({name} k) = ↑(({name}N k)[z]?.getD 0) := by\n  apply ready _ _ hz\n  interval_cases k\n'+''.join(f'  · exact {name}OK{k}\n'for k in range(9))+f'#print axioms {name}Valid\n')
    out.append('end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length.Minimal.Bank\n')
    Path('Uniform2754ChainCompactWindowBank.lean').write_text(''.join(out))
generate()
