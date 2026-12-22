"""Exact scalar certificate at population 77. No terminal or ordinary binary tables."""
from collections import Counter
from fractions import Fraction as Q
from math import comb,factorial
from itertools import product
from pathlib import Path
import re
import json

N=77
K=10
x=Q(N,2048)
rho=sum(a*x**i for i,a in enumerate([0,1,1,3,8,27,84]))+Q(280000,1048576)*(4*x)**7/(1-4*x)
assert 0<rho<Q(1,25)
guard={(int(i),int(j)):int(v) for i,j,v in re.findall(r'\| (\d+),(\d+) => (\d+)',Path('Alias29PinAllInvoice.lean').read_text())}
assert set(guard)=={(a,b) for a in range(5) for b in range(5-a)}
F=[sum(Q(comb(i,a)*p,1020**(1+a+b)*factorial(b))*x**b for (a,b),p in guard.items()) for i in range(N+1)]
tail=sum(F[i]*(13*x)**i/factorial(i) for i in range(K+1,N+1))
assert tail<Q(152,10**11)
middle=json.loads(Path("UniformSum.json").read_text())['middle']
c,total,radix=middle[6]
assert middle[6]==middle[7]==middle[8] and radix==2025
caps=(c,)*4
weights=[(i+1)*radix//315-i*radix//315 for i in range(315)]
from collections import defaultdict
dblock=defaultdict(list)
R=sum(weights)
words=[w for w in product(*(range(c+1)for c in caps)) if sum(w)==total]
assert len(words)==len(weights)==315
rows=Counter()
for target,weight in zip(words,weights):
    # Count helpers failing all coordinates in each subset simultaneously.
    f=[0]*16
    for w,v in zip(words,weights):
        f[sum((u<t)<<i for i,(u,t) in enumerate(zip(w,target)))]+=v
    for bit in (1,2,4,8):
        for m in range(16):
            if not m&bit:f[m]+=f[m+bit]
    assert f[0]==R
    for m in range(16):
        def center(start):
            leave=sum((8>>(r-start))*f[m&((1<<r)-(1<<start))] for r in range(start,4) if not (m>>r)&1)
            stay=(1<<start)*f[m&(16-(1<<start))]
            return leave,stay
        c,d=center(0)
        a=b=0
        for i in range(4):
            l,s=center(i+1)
            assert l%2==s%2==0
            a+=(0 if m&(1<<i) else 8*R)+8*f[m&(1<<i)]+l//2
            b+=s//2
        if m==0:assert c+d==16*R and a+b==96*R
        r=m.bit_count()
        dblock[c,d,a,b].append(words.index(target)*16+m)
        rows[c,d,a,b]+=weight*25**(4-r)*(-24)**r

def mul(x,p,r):
    return [x[0]*p]+[v*r+w*p for v,w in zip(x,x[1:])]+[x[-1]*r]
G=[[[0]*(k+j+1) for j in range(K+1-k)] for k in range(K+1)]
for (c,d,a,b),w in rows.items():
    if not w:continue
    u=[w]
    for k,row in enumerate(G):
        v=u
        for z in row:
            for i,y in enumerate(v):z[i]+=y
            v=mul(v,a,b)
        u=mul(u,c,d)

L=[[Q(0)]*(K+1) for _ in range(K+1)]
for k,row in enumerate(G):
    for j,z in enumerate(row):
        assert min(z)>=0
        scale=x**j/(R*25**4*(16*R)**(k+j)*factorial(j))
        for i,y in enumerate(z):L[k][i]+=scale*y
def apply(f):
    return [sum(a*b for a,b in zip(row,f)) for row in L]
main=sum(y*x**k/factorial(k) for k,y in enumerate(apply(apply(F))))
assert main+tail<Q(1,2**25)

def pack(z):
    assert all(0<=v<2**224 for v in z)
    return sum(v<<(224*i) for i,v in enumerate(z))
h = '''import Uniform2754ChainScalarProof
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000

def packed : ℕ → ℕ → ℕ
'''
for k,row in enumerate(G):
    for j,z in enumerate(row):
        h+=f'| {k},{j} => 0x{pack(z):x}\n'
h+='''| _,_ => 0

def coeff (k j i : ℕ) := (packed k j >>> (224*i)) % 2^224

def scale (k j : ℕ) : ℚ :=
  x^j / (2025 * 25^4 * 32400^(k+j) * j.factorial)

def step (k i : ℕ) : ℚ :=
  rs (fun j => coeff k j i * scale k j) (11-k)

def act (f : ℕ → ℚ) (k : ℕ) : ℚ := rs (fun i => step k i * f i) 11
def front : ℚ := rs (fun k => x^k / k.factorial * act (act guard) k) 11

theorem frontOK : front ≤ 22924076604 / 2^60 := by decide +kernel

theorem scalar : front + tail < 1 / 2^25 := combine frontOK

#print axioms scalar
end Uniform2754.ChainScalarProof
'''
Path('Uniform2754ChainScalarProofFront.lean').write_text(h)
h="""import Uniform2754ChainScalarProofFront
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000

def atoms : ℕ → ℕ
"""
data=[]
for (c,d,a,b),w in rows.items():
    assert c+d<=16*2025 and a+b<=96*2025 and abs(w)<2**31
    data.append(c + (d<<16) + (a<<32) + (b<<50) + ((w+2**31)<<68))
for i in range(0,len(data),32):
    h+=f"| {i//32} => 0x{sum(v<<(100*j) for j,v in enumerate(data[i:i+32])):x}\n"
h+="""| _ => 0

def read (n : ℕ) := (atoms (n/32) >>> (100*(n%32))) % 2^100
def weight (n : ℕ) : ℤ := ((read n >>> 68 : ℕ) : ℤ) - 2^31
def center (n : ℕ) := read n % 2^16 + ((read n >>> 16) % 2^16)*2^224
def fresh (n : ℕ) := (read n >>> 32) % 2^18 + ((read n >>> 50) % 2^18)*2^224

def poly (n k j : ℕ) : ℤ := weight n * ((center n ^ k * fresh n ^ j : ℕ) : ℤ)
def accum (k j : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => accum k j n + poly n k j

def fullRow (k j : ℕ) := accum k j 1943 = (packed k j : ℤ)
instance (k j : ℕ) : Decidable (fullRow k j) := inferInstanceAs (Decidable (_ = _))
"""
for k,row in enumerate(G):
    h+=f"theorem row{k} : ∀ j : Fin {len(row)}, fullRow {k} j.val := by decide +kernel\n"
h+="""
theorem atom_eq (k j : ℕ) (h : k+j ≤ 10) :
    ∑ n ∈ range 1943, poly n k j = (packed k j : ℤ) := by
  have a (t : ℕ) : ∑ n ∈ range t, poly n k j = accum k j t := by
    induction t with
    | zero => simp [accum]
    | succ t ih => rw [sum_range_succ,ih,accum]
  rw [a]
  have lo : k ≤ 10 := by omega
  interval_cases k
"""
for k in range(11): h+=f"  · exact row{k} ⟨j,by omega⟩\n"
h+="#print axioms atom_eq\nend Uniform2754.ChainScalarProof\n"
Path('Uniform2754ChainScalarProofAtoms.lean').write_text(h)
def binary(name,xs,bits,per):
    h=f'def {name}Raw : ℕ → ℕ\n'
    assert all(0<=int(v)<2**bits for v in xs)
    for i in range(0,len(xs),per):
        h+=f"| {i//per} => 0x{sum(int(v)<<(bits*j) for j,v in enumerate(xs[i:i+per])):x}\n"
    return h+f'| _ => 0\n\ndef {name} (i : ℕ) := ({name}Raw (i/{per}) >>> ({bits}*(i%{per}))) % 2^{bits}\n'
names=[sum(x<<(3*(3-i)) for i,x in enumerate(w)) for w in words]
moments=[]
for t in words:
    moments.append(sum(sum(v for w,v in zip(words,weights) if all(w[i]<t[i] for i in range(4)if m>>i&1))<<(12*m)for m in range(16)))
h="""import Uniform2754ChainScalarProofFront
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000
set_option Elab.async false

"""
h+=binary('word',names,12,96)
h+=binary('moments',moments,192,16)
h+="""
def mass (i : ℕ) := (i+1)*2025/315-i*2025/315
def digit (i b : ℕ) := (word i >>> (3*(3-b))) % 8
def validWord (i : ℕ) := digit i 0 + digit i 1 + digit i 2 + digit i 3 = 12
def strict (t s b : ℕ) := if digit s b < digit t b then 2^b else 0
def mask (t s : ℕ) := strict t s 0 + strict t s 1 + strict t s 2 + strict t s 3
def zeta (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => zeta m i + if m &&& i = i then 2^(12*i) else 0
def collect (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => collect t i + mass i * zeta (mask t i) 16

theorem ranksValid : ∀ i : Fin 315, digit i 0 + digit i 1 + digit i 2 + digit i 3 = 12 ∧
    (i.val = 0 ∨ word (i.val-1) < word i) := by decide +kernel

theorem ranksCount :
    (List.range 4096).countP (fun n =>
      decide (n%8 + n/8%8 + n/64%8 + n/512 = 12)) = 315 := by decide +kernel
"""
for i in range(0,315,35):
    h+=f"theorem checks{i} : ∀ i : Fin 35, collect (i.val+{i}) 315 = moments (i.val+{i}) := by decide +kernel\n"
h+="""theorem moments_eq (t : ℕ) (ht : t < 315) :
    ∑ i ∈ range 315, mass i * zeta (mask t i) 16 = moments t := by
  have eq (n : ℕ) : ∑ i ∈ range n, mass i * zeta (mask t i) 16 = collect t n := by
    induction n with
    | zero => simp [collect]
    | succ n ih => rw [sum_range_succ,ih,collect]
  rw [eq]
"""
for i in range(0,315,35):
    h+=f"  {'by_cases h : t < '+str(i+35) if i<280 else 'have h : t < 315 := ht'}\n  · have e := checks{i} ⟨t-{i},by omega⟩\n    simp only [show (⟨t-{i},by omega⟩ : Fin 35).val+{i} = t by dsimp <;> omega] at e\n    exact e\n"
h+="#print axioms moments_eq\nend Uniform2754.ChainScalarProof\n"
Path('Uniform2754ChainScalarProofRank.lean').write_text(h)
indices=[]
ends=[0]
for key in rows:
    indices.extend(dblock[key])
    ends.append(len(indices))
assert sorted(indices)==list(range(5040))
inverse=[0]*5040
for i,v in enumerate(indices):inverse[v]=i
h="""import Uniform2754ChainScalarProofAtoms
import Uniform2754ChainScalarProofRank
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 10000
set_option Elab.async false
"""
h+=binary('idx',indices,13,128)+binary('inv',inverse,13,128)+binary('offset',ends,13,128)
h+="""
def fr (t m : ℕ) := (moments t >>> (12*m)) % 4096
def absent (m i : ℕ) := m &&& 2^i = 0
instance (m i : ℕ) : Decidable (absent m i) := inferInstanceAs (Decidable (_ = _))

def leave (t m a i : ℕ) :=
  if a ≤ i ∧ absent m i then (8 >>> (i-a)) * fr t (m &&& (2^i-2^a)) else 0
def stay (t m a : ℕ) := 2^a * fr t (m &&& (16-2^a))
def left (t m a : ℕ) :=
  leave t m a 0 + leave t m a 1 + leave t m a 2 + leave t m a 3
def ar (t m i : ℕ) :=
  (if absent m i then 8*2025 else 0) + 8*fr t (m &&& 2^i) + left t m (i+1)/2
def br (t m i : ℕ) := stay t m (i+1)/2
def C (t m : ℕ) := left t m 0 + stay t m 0 * 2^224
def A (t m : ℕ) := ar t m 0 + ar t m 1 + ar t m 2 + ar t m 3 +
     (br t m 0 + br t m 1 + br t m 2 + br t m 3) * 2^224
def degree (m : ℕ) := m%2 + m/2%2 + m/4%2 + m/8%2
def W (r : ℕ) : ℤ := mass (r/16) * 25^(4-degree (r%16)) * (-24)^degree (r%16)
def sample (r k j : ℕ) : ℤ :=
  W r * ((C (r/16) (r%16) ^ k * A (r/16) (r%16) ^ j : ℕ) : ℤ)
def consume (c a l : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 =>
    let r := idx (l+n)
    consume c a l n + if C (r/16) (r%16) = c ∧ A (r/16) (r%16) = a then W r else 0
def grouped (i : ℕ) :=
  consume (center i) (fresh i) (offset i) (offset (i+1)-offset i)

def compareAt (i n : ℕ) : Bool :=
  let r := idx (offset i+n)
  decide (C (r/16) (r%16) = center i ∧ A (r/16) (r%16) = fresh i)
def agrees (i : ℕ) :=
  (List.range (offset (i+1)-offset i)).all (compareAt i)

theorem perm : ∀ i : Fin 5040, idx i < 5040 ∧ inv (idx i) = i.val := by decide +kernel
theorem limits : offset 0 = 0 ∧ offset 1943 = 5040 := by decide +kernel
"""
for i in range(0,1943,100):
    h+=f"theorem ok{i} : ∀ i : Fin {min(100,1943-i)}, offset (i.val+{i}) ≤ offset (i.val+{i}+1) ∧ agrees (i.val+{i}) = true ∧ grouped (i.val+{i}) = weight (i.val+{i}) := by decide +kernel\n"
h+='''theorem checks (n : ℕ) (hn : n < 1943) :
    offset n ≤ offset (n+1) ∧ agrees n = true ∧ grouped n = weight n := by
'''
for i in range(0,1943,100):
    d=min(100,1943-i)
    h+=f"  {'by_cases h : n < '+str(i+d) if i<1900 else 'have h : n < 1943 := hn'}\n  · have e := ok{i} ⟨n-{i},by omega⟩\n    rw [show (⟨n-{i},by omega⟩ : Fin {d}).val+{i} = n by dsimp <;> omega] at e\n    exact e\n"
h+="#print axioms checks\nend Uniform2754.ChainScalarProof\n"
Path('Uniform2754ChainScalarProofGroups.lean').write_text(h)
