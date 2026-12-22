"""Pack the pair-law fields and reproduce the eight integer cost searches."""
from pathlib import Path
import ast, bisect, math, re, sys
data = Path(sys.argv[1])
here = Path.cwd()
src = (data / "Alt131.lean").read_text()
tables = {2: [], 3: [], 4: []}
for line in (data / "pairlaw.txt").read_text().splitlines():
    b,j,*fields=map(int,line.split())
    assert j==len(tables[b]) and len(fields)==80
    assert all(0<=x<=2**20 for x in fields)
    tables[b].append(sum(x<<(21*i) for i,x in enumerate(fields)))
pairs = {b:rows[2:] for b,rows in tables.items()}
u45=pow(math.factorial(45),-1,(2**360+1)**80)
Path('Alias29PortPairTab.lean').write_text('''import Alias29PortPairEval

/-! The pair law for 4, 8 and 16 residues as a table of upper bounds over `2 ^ 20` (rounded up from the exact
values), checked by the kernel. Row `t` is for lists of `(t + 1) / 2` and `t / 2` entries; 21 bits per `T`. -/

namespace ShrincsGolfCandidate.Match.Pair

/-- `2 ^ 2` residues, at most 40 entries in total. -/
def tab2 : List ℕ := [
'''+',\n'.join('  '+hex(x) for x in tables[2]) + ''']

/-- `2 ^ 3` residues, at most 60 entries in total. -/
def tab3 : List ℕ := [
'''+',\n'.join('  '+hex(x) for x in tables[3]) + ''']

/-- `2 ^ 4` residues, at most 90 entries in total. -/
def tab4 : List ℕ := [
'''+',\n'.join('  '+hex(x) for x in tables[4]) + ''']

/-- Inverse of `45!`. -/
def u45 : ℕ :=
  '''+hex(u45)+'''

set_option maxRecDepth 100000 in
theorem tab_ok : check 46 80 (2 ^ 360 + 1) 57640 (2 ^ 57640) u45 [[], tab2, tab3, tab4] = true := by decide +kernel

end ShrincsGolfCandidate.Match.Pair
''')
Path('Alias29SearchCost.lean').write_text('''import Std
/-! Integer evaluator extracted from hybrid-sub Match CostEval, CostRoot, PairEval,
PairTab, PairUse and UnsentTab1. Keep the conservative Chebyshev bound used
in game_cost rather than relying on the newer fourth moment evaluator. -/
namespace Alias29.SearchCost
local notation "ℕ" => Nat
def tab2 : List ℕ := '''+str([0,0]+pairs[2]) + '''
def tab3 : List ℕ := '''+str([0,0]+pairs[3]) + '''
def tab4 : List ℕ := '''+str([0,0]+pairs[4]) + '''
def tab : ℕ → List ℕ
  | 2 => tab2 | 3 => tab3 | 4 => tab4 | _ => []
def ent (r T : ℕ) : ℕ := r / (2 ^ 21) ^ T % 2 ^ 21
noncomputable def fn {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)
theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl

def S : ℕ := 18446744073709551616
def W : ℕ := 4294967296

/-- Points: key of a length (product or sum of the two lists), cost there. -/
inductive Pl
  | nil
  | cons (p g : ℕ) (t : Pl)

/-- Product over `S`, rounded up. -/
def up (a b : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul a b) S)

/-- Costs at `2 j, 2 j + 1, ...` entries; `a = A j`, then `B j, ...` and `A (j + 1), ...`; `x` bounds `z ^ (2 j)`. -/
noncomputable def pts (key : ℕ → ℕ → ℕ) (z : ℕ) (Bs : List ℕ) : ℕ → ℕ → ℕ → List ℕ → Pl :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → Pl) (fun _ _ _ _ => .nil)
    (fun b _ ih j x a As => fn (up (up x a) b) fun g => fn (key j j) fun p => .cons p g
      (List.rec (motive := fun _ => Pl) .nil (fun a' as _ => fn (up x z) fun x => fn (up (up x a') b) fun g =>
        fn (key (Nat.succ j) j) fun p => .cons p g (fn (up x z) fun x => fn (Nat.succ j) fun j => ih j x a' as)) As)) Bs

/-- Keep the points number `n` from a sparse set; `s` is the number of the first one. -/
noncomputable def thin (D : ℕ) (l : Pl) : ℕ → ℕ → Pl :=
  Pl.rec (motive := fun _ => ℕ → ℕ → Pl) (fun _ _ => .nil)
    (fun p g _ ih s n => fn (Nat.succ s) fun s' => cond (Nat.beq s n)
      (.cons p g (fn (Nat.add s' (Nat.div s D)) fun n => ih s' n)) (ih s' n)) l

/-- Drop the points with key at most `X`. -/
noncomputable def dropP (X : ℕ) (l : Pl) : Pl :=
  Pl.rec (motive := fun _ => Pl) .nil (fun p g t ih => cond (Nat.ble p X) ih (.cons p g t)) l

noncomputable def lastG (l : Pl) : ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ) (fun d => d) (fun _ g _ ih _ => ih g) l

noncomputable def headP (l : Pl) : ℕ := Pl.rec (motive := fun _ => ℕ) S (fun p _ _ _ => p) l

/-- One point. -/
noncomputable def one (v g q acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  fn v fun v => cond (Nat.blt v q) (fn (Nat.add acc (Nat.mul g (Nat.sub q v))) fun acc => k v acc) (k q acc)

/-- Mean cost over all points of a list. -/
noncomputable def run (u : ℕ → ℕ) (gE : ℕ) (l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun q acc => Nat.add acc (Nat.mul q gE)) (fun p g _ ih q acc => one (u p) g q acc ih) l

/-- The same over `l` up to the key `pc`, then over `cs`. -/
noncomputable def run1 (u : ℕ → ℕ) (gE pc : ℕ) (cs l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
    (fun p g _ ih q acc => cond (Nat.blt p pc) (one (u p) g q acc ih) (run u gE cs q acc)) l

/-- The same with rows of the pair table. -/
noncomputable def run0 (u : ℕ → ℕ) (gE pc T : ℕ) (cs : Pl) (rs : List ℕ) : Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ → ℕ) (run1 u gE pc cs)
    (fun r _ ih l => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
      (fun p g t _ q acc => cond (Nat.blt p pc)
        (one (u p) g q acc fun q acc => one (Nat.mul (ent r T) 4096) g q acc (ih t)) (run u gE cs q acc)) l) rs

/-- One-sided Chebyshev bound, `X = (T - 1) c`, `c1 = c - 1`. -/
noncomputable def cheb (X c1 p : ℕ) : ℕ := cond (Nat.ble p X) W
  (fn (Nat.mul p c1) fun v => fn (Nat.sub p X) fun d => Nat.succ (Nat.div (Nat.mul v W) (Nat.add v (Nat.mul d d))))

/-- Check the bounds `vs` for `T, ...`; each holds back to the one before. -/
noncomputable def cells (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl → Pl → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Pl → Pl → Bool) (fun _ _ _ _ => true)
    (fun v _ ih T pv l cs => fn (Nat.mul (Nat.pred T) c) fun X => fn (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
      (fun (l cs : Pl) => fn (headP cs) fun pc =>
        cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T 80) (run0 (cheb X (Nat.pred c)) gE pc (Nat.pred T) cs rs G W 0) (run1 (cheb X (Nat.pred c)) gE pc cs l W 0))
          (Nat.mul v W)) (fn (Nat.add T (cond (Nat.blt T D) 1 (Nat.div T D))) fun T => ih T v l cs) false) false)
        (dropP X l) (dropP thr cs)) vs

/-- Expand: one entry for each `j`. `T` is the last index of the next cell, `k` copies of the value go up to it. -/
def expd (D : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | v :: vs, T, k => List.replicate k v ++ expd D vs (T + (if T < D then 1 else T / D)) (if T < D then 1 else T / D)

/-- Table from its cells: `j = 0`, then `1, 2, ...`. -/
def full (D : ℕ) (vs : List ℕ) : List ℕ := S :: expd D vs 1 1

/-- Rows of the pair table from two entries on. -/
def prow (b : ℕ) : List ℕ := (tab b).tail.tail

/-- Points from two entries on, for lists of at most `C`. -/
noncomputable def grid (key : ℕ → ℕ → ℕ) (z C : ℕ) (A B : List ℕ) : Pl :=
  pts key z (B.tail.take C) 1 (up z z) (A.getD 1 0) (A.tail.tail.take (C - 1))

/-- One level: matched bits `b`, tables `A`, `B` of the children with lists of at most `C`, cells `vs`. -/
noncomputable def lev (z b C : ℕ) (A B vs : List ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => fn (lastG G 0) fun gE => cells (2 ^ b) gE 200 (match b with | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
      (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)

noncomputable def pwU (x f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => S)
    (fun _ ih n => fn (ih (Nat.div n 2)) fun r => cond (Nat.beq (Nat.mod n 2) 1) (up (up r r) x) (up r r)) f

def dn (a b : ℕ) : ℕ := Nat.div (Nat.mul a b) S
noncomputable def pwL (x f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => S)
    (fun _ ih n => fn (ih (Nat.div n 2)) fun r => cond (Nat.beq (Nat.mod n 2) 1) (dn (dn r r) x) (dn r r)) f
noncomputable def ur (c s : ℕ) : ℕ := fn ((s + 1) / 2) fun n => fn (s / 2) fun m => cond (Nat.ble n (Nat.min c 8191))
  (Nat.succ (Nat.div (pwU (S - S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c)) 13 n) W)) W
noncomputable def rt (z b C : ℕ) (A B : List ℕ) (R : ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => Nat.ble (run (ur (2 ^ b)) (lastG G 0) (thin 400 G 2 2) W 0) (R * W)) (grid Nat.add z C A B)
def fa (σ K r m : ℕ) : ℕ := σ + (K - σ) * (r + m - 1) / (r * m) + 1

/-- Chance, over `W`, of no accepted pair after `s` entries, with `r` residues. `E0` bounds `exp (-y / r)`, `E1` bounds `exp (y ^ 2 / (2 r))`, both over `S`. -/
noncomputable def uv (r E0 E1 s : ℕ) : ℕ := fn ((s + 1) / 2) fun n => fn (s / 2) fun m => cond (Nat.blt 0 m && Nat.ble n 8191)
  (fn (pwU E1 39 (n * (m * m))) fun K => fn (fa S K r m) fun F => up (pwU E0 26 (n * m)) F / W + 1) W
structure Jn where
  (b C B yn yu E0 E1 R0 R : ℕ)

/-- `1` over the scale of the accepted share. -/
def Tt : ℕ := 2 ^ 144

/-- The rate lies between `za` and `zn`. -/
noncomputable def Jn.ok (J : Jn) (za zn : ℕ) : Bool :=
  Nat.ble J.B Tt && (Nat.blt 0 J.yn && (Nat.ble (J.yn * Tt + (Tt - J.B) * zn) (S * Tt) && (Nat.ble (S * Tt) (J.yu * Tt + (Tt - J.B) * za) &&
  (Nat.ble J.yu S && (Nat.ble (2 ^ J.b * 2 ^ J.b * S * S + J.yn * J.yn) (2 ^ J.b * 2 ^ J.b * J.E0 * S + 2 ^ J.b * S * J.yn) &&
  (Nat.ble (S * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S) + (2 * 2 ^ J.b * S * S) * (J.yu * J.yu) + (J.yu * J.yu) * (J.yu * J.yu)))
    (J.E1 * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S))) &&
  Nat.ble (J.B * zn * J.R0) (J.R * Tt * J.yn)))))))
noncomputable def rtU (za zn : ℕ) (J : Jn) (A D : List ℕ) : Bool :=
  J.ok za zn && (Nat.blt J.C A.length && Nat.blt J.C D.length && Nat.blt 0 J.C &&
    (fun G => Nat.ble (run (uv (2 ^ J.b) J.E0 J.E1) (lastG G 0) (thin 400 G 2 2) W 0) (J.R0 * W)) (grid Nat.add zn J.C A D))
end Alias29.SearchCost
''')
ls=ast.literal_eval(re.search(r"^def ls .* := (.*)",src,re.M)[1])
mb=[[6, 8, 9, 7, 6, 5, 5], [6, 8, 9, 7, 6, 5, 4, 4], [6, 9, 9, 7, 6, 5, 5], [19, 8, 7, 6, 4, 4, 4], [6, 9, 9, 4, 4]]
S=2**64
W=2**32
def ceil(x,y):return (x+y-1)//y
def up(a,b):return a*b//S+1
def pw(x,n,upper=True):
    if not n:return S
    r=pw(x,n//2,upper)
    t=r*r//S+upper
    return t*x//S+upper if n%2 else t
def thin(d,L):
    i=0
    while i<L:
        yield i
        i+=1+(i+2)//d
def grid(z,C,A,B,mul):
    assert C<len(A) and C<len(B)
    p,g=[],[]
    t=up(z,z)
    for h in range(2,C*2+1):
        n,m=(h+1)//2,h//2
        p.append(n*m if mul else h)
        g.append(up(up(t,A[n]),B[m]))
        t=up(t,z)
    return p,g
def level(z,b,C,A,B,cap):
    p,g=grid(z,C,A,B,True)
    cs=list(thin(48,len(p)))
    pc=[p[i]for i in cs]
    vs=[S];T=1
    c=2**b
    while len(vs)<=cap:
        X=(T-1)*c
        thr=X+X//8+16*c+{2:401,3:901,4:2026}.get(b,0)
        j=bisect.bisect_right(pc,thr)
        end=cs[j]if j<len(cs)else len(p)
        start=bisect.bisect_right(p,X) if T>80 else 0
        acc,q=0,W
        rows=pairs.get(b,())if T<=80 else ()
        for seq in [range(start,end),cs[j:]]:
            for i in seq:
                d=p[i]-X
                if d>0:
                    v=p[i]*(c-1)
                    h=v*W//(v+d*d)+1
                    if h<q:acc+=g[i]*(q-h);q=h
                if i<len(rows) and i<end:
                    h=((rows[i]>>(21*(T-1)))%(2**21))*4096
                    if h<q:acc+=g[i]*(q-h);q=h
        cost=max(vs[-1],ceil(acc+q*g[-1],W))
        step=max(1,T//200)
        vs.extend([cost]*(T-len(vs)+1))
        T+=step
    return vs
new=[list(x)for x in ls]
new[4]=[6839,1965,1096,157,76]
new[1]=[8298,1534,990,413,206,116,72,63]
def pu(x,n,f):
 if f==0:
  assert n==0
  return S
 r=pu(x,n//2,f-1)
 t=up(r,r)
 return up(t,x) if n%2 else t
def final(z,b,C,A,B,hit):
    p,g=grid(z,C,A,B,False)
    r=2**b
    if hit:
        T=2**144
        yn=S-(ceil((T-hit)*z,T))
        yu=S-((T-hit)*(z-24)//T)
        E0=ceil(r*r*S*S+yn*yn-r*S*yn,r*r*S)
        D=2*r*S*S
        E1=ceil(S*(D**2+D*yu**2+yu**4),D**2)
    acc,q=0,W
    for i in thin(400,len(p)):
        n,m=(p[i]+1)//2,p[i]//2
        if hit:
            if n>8191:continue
            K=pu(E1,n*m*m,39)
            f=S+(K-S)*(r+m-1)//(r*m)+1
            v=up(pu(E0,n*m,26),f)//W+1
        else:
            if n>min(8191,r):continue
            v=pu(S-S*((2*r*m-m*m)*(r-n))//(2*r**3),n,13)//W+1
        if v<q:acc+=g[i]*(q-v);q=v
    R0=ceil(acc+q*g[-1],W)
    return (yn,yu,E0,E1,R0,ceil(hit*z*R0,T*yn)) if hit else (R0,)
def run(i):
 t=min(i,4)
 key=i==7
 z=18447261662779191468 if key else 18446798701602677395
 if key:t=3
 h=[8,9,8,8,4,5,6,8][i]
 nd=[256,480,256,156,16,32,64,156][i]
 r=[10,9,10,12,422][t]
 profile=new[t]
 names={}
 out=['''import Alias29SearchCost
namespace Alias29.SearchCost.T%d
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def tips := List.replicate %d S
'''%(i,r+1)]
 def node(d,j):
  m=h-d-1
  if m<0 or (m==0 and nd<=2*j):return r,[S]*(r+1),'tips'
  b=(7 if t==4 else 0)if m==0 or (m==1 and nd<=4*j)else mb[t][d]
  c,A,l=node(d+1,2*j)
  v,B,u=node(d+1,2*j+1)
  assert c==v
  if d==0:return b,c,A,l,B,u
  cap=profile[d-1]
  k=(b,c,l,u,cap)
  if k not in names:
   a=level(z,b,c,A,B,cap)
   vals=[];j0=1
   while j0<len(a):
    vals.append(a[j0]);j0+=max(1,j0//200)
   assert len(a)>cap
   idx=len(names)+1
   out.append(f'def v{idx} : List Nat := {vals}\ntheorem lev{idx} : lev {z} {b} {c} {l} {u} v{idx} = true ∧ {cap} < (full 200 v{idx}).length := by decide +kernel\n')
   names[k]=(cap,a,f'(full 200 v{idx})')
  return names[k]
 b,c,A,l,B,u=node(0,0)
 layer=(t+1)%4 if t<3 else 0
 def vals(name):return list(map(int,re.findall('=> ([0-9]+)',re.search('^def '+name+' .*',src,re.M)[0])))
 hit=(2**24//131)*vals('NS')[layer] if t!=3 else 0
 sr=vals('SrN')[layer] if hit else 10**10
 row=final(z,b,c,A,B,hit)
 R=row[-1]
 if hit:
  out.append('def J : Jn := ⟨'+','.join(map(str,[b,c,hit,*row]))+'⟩\n')
  out.append(f'theorem root : rtU {z-24} {z} J {l} {u} = true := by decide +kernel\n')
 else:out.append(f'theorem root : rt {z} {b} {c} {l} {u} {R} = true := by decide +kernel\n')
 margin=2**40+1 if hit else 1
 nodes=[510,990,510,410,30,62,126,410][i]
 price=[33024,36375,35769,12478,18038,18890,21637,12511][i]
 n=nodes+price-bool(hit)
 slack=pw(z-24,n,False)*sr-(R+margin)*10**10
 print('tree',i,'nodes',nodes,'fee',price,'margin scaled',slack,flush=True)
 assert slack>=0
 out.append(f'theorem fee : ({R}+{margin})*10^10 ≤ pwL {z-24} 16 {n} * {sr} := by decide +kernel\n')
 out.append(f'#print axioms root\n#print axioms fee\nend Alias29.SearchCost.T{i}\n')
 (here/f'Alias29Cost{i}.lean').write_text(''.join(out))
for i in (7,3,4,5,6,0,1,2):run(i)
