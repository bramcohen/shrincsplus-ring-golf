"""Generate the broad ledgers and the large-degree coefficient sums."""
from pathlib import Path
import rates as a
from tiles_lib import capital
def flat(x):
    return [v for vs in x for v in vs]
def generate(q):
    H=[a.terminal(k,0,q-k if q-k!=1 else 0,2 if q-k>=2 else 0,int(k<q),True)for k in range(q+1)]
    out={'b11':flat(H)}
    for b in range(10,0,-1):
        for u in ((16,32,64) if b==1 else (16,)):
            block=u.bit_length()-4 if b==1 else 4 if b<8 else 5
            def wide(t,tag):return H[t]
            U=[]
            for k in range(q+1):
                n=q-k
                U.append(a.sumRates(((p*2048**(n-d),a.combine(a.mixed(block,k,d),wide)) for d,p in enumerate(a.binRates(n))),2048**n))
            assert all(x<=y for x,y,z in U)
            if b>1:
                H=U
                out['b'+str(b)]=flat(H)
            else:
                out['u'+str(u)]=flat(U)
    return out


def blob(row):
    assert all(0<=x<2**208 for x in row)
    return hex(sum(x<<(208*i) for i,x in enumerate(row)))
def packed(t,i):
    return hex(sum(16*capital(4-t,d)[i]<<(416*(d-13)) for d in range(13,45)))
Path('Uniform2754PairedHighMass.lean').write_text('''import Uniform2754PairedHighTailCap
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
open FastRows
set_option maxHeartbeats 420000000
set_option maxRecDepth 83000
def term (t d : Nat) (i : Bool) (e : Nat) :=
  2 * (Bare.claim t d e false 1 i 0 +
       Bare.claim t d e false 1 i 1 + Bare.claim t d e false 1 i 2)
def base (t d : Nat) (i : Bool) := acc (term t d i) (d+1)
def packed (t : Nat) (i : Bool) : Nat :=
  match t,i with
  | 0,false => '''+packed(0,0)+'''
  | 0,true => '''+packed(0,1)+'''
  | 1,false => '''+packed(1,0)+'''
  | 1,true => '''+packed(1,1)+'''
  | 2,false => '''+packed(2,0)+'''
  | 2,true => '''+packed(2,1)+'''
  | 3,false => '''+packed(3,0)+'''
  | 3,true => '''+packed(3,1)+'''
  | _,_ => 0
def readBase (t d : Nat) (i : Bool) := (packed t i >>> (416*(d-13))) % 2^416
def test (t : Nat) (i : Bool) := (List.range 32).all fun j =>
  decide (readBase t (13+j) i = base t (13+j) i)
def mass (u b k d : Nat) (i : Bool) :=
  if 13 ≤ d ∧ d ≤ 44 ∧ starts u b < 4 then
    (radix b^(k+d+1)*16^k)*readBase (starts u b) d i
  else capital registered u b k d false i
def upperFast (u b : Nat) (B : Rates) (f k d : Nat) :=
  let g := reducedGain B f
  roundUp (mass u b k d (decide (f=2)) * canon (k+d) (fun s => acc (flat g) ((s+1)*6))) (unit b (k+d))
def quick (u b : Nat) (B : Rates) (f k d : Nat) :=
  if d < 13 then arrival u b B f k d else upperFast u b B f k d
def checkFast (u b : Nat) (B : Rates) (A : Arrivals) (k f lo n : Nat) :=
  (List.range n).all fun j => decide (quick u b B f k (lo+j) ≤ A f k (lo+j))
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass
''')
data=generate(50)
Path('Uniform2754PairedHighMediumRun.lean').write_text('''import Uniform2754PairedHighBatch
namespace Alias29.PairLite.Tape.P2Kernel.M
def cache (g : Wide) (z : Nat) : Wide := fun f k =>
  if f<3 ∧ k<51 then read z f k else g f k
def g11 := compress (memo (fastFinish 50))
def z11 : Nat := '''+blob(data['b11'])+'''
def w11 := cache g11 z11
def z10 : Nat := '''+blob(data['b10'])+'''
def stage10 := sharedBroad 16 10 50 (expand w11)
def w10 := cache stage10 z10
def z9 : Nat := '''+blob(data['b9'])+'''
def stage9 := sharedBroad 16 9 50 (expand w10)
def w9 := cache stage9 z9
def z8 : Nat := '''+blob(data['b8'])+'''
def stage8 := sharedBroad 16 8 50 (expand w9)
def w8 := cache stage8 z8
def z7 : Nat := '''+blob(data['b7'])+'''
def stage7 := sharedBroad 16 7 50 (expand w8)
def w7 := cache stage7 z7
def z6 : Nat := '''+blob(data['b6'])+'''
def stage6 := sharedBroad 16 6 50 (expand w7)
def w6 := cache stage6 z6
def z5 : Nat := '''+blob(data['b5'])+'''
def stage5 := sharedBroad 16 5 50 (expand w6)
def w5 := cache stage5 z5
def z4 : Nat := '''+blob(data['b4'])+'''
def stage4 := sharedBroad 16 4 50 (expand w5)
def w4 := cache stage4 z4
def z3 : Nat := '''+blob(data['b3'])+'''
def stage3 := sharedBroad 16 3 50 (expand w4)
def w3 := cache stage3 z3
def z2 : Nat := '''+blob(data['b2'])+'''
def stage2 := sharedBroad 16 2 50 (expand w3)
def w2 := cache stage2 z2
def zU16 : Nat := '''+blob(data['u16'])+'''
def stageU16 := sharedBroad 16 1 50 (expand w2)
def wU16 := cache stageU16 zU16
def zU32 : Nat := '''+blob(data['u32'])+'''
def stageU32 := sharedBroad 32 1 50 (expand w2)
def wU32 := cache stageU32 zU32
def zU64 : Nat := '''+blob(data['u64'])+'''
def stageU64 := sharedBroad 64 1 50 (expand w2)
def wU64 := cache stageU64 zU64
end Alias29.PairLite.Tape.P2Kernel.M
''')
data=generate(73)
Path('Uniform2754PairedHighRun.lean').write_text('''import Uniform2754PairedHighBatch
namespace Alias29.PairLite.Tape.P2Kernel
def w10 := cached g10 z10
def z9 : Nat := '''+blob(data['b9'])+'''
def stage9 := sharedBroad 16 9 73 (expand w10)
def w9 := cached stage9 z9
def z8 : Nat := '''+blob(data['b8'])+'''
def stage8 := sharedBroad 16 8 73 (expand w9)
def w8 := cached stage8 z8
def z7 : Nat := '''+blob(data['b7'])+'''
def stage7 := sharedBroad 16 7 73 (expand w8)
def w7 := cached stage7 z7
def z6 : Nat := '''+blob(data['b6'])+'''
def stage6 := sharedBroad 16 6 73 (expand w7)
def w6 := cached stage6 z6
def z5 : Nat := '''+blob(data['b5'])+'''
def stage5 := sharedBroad 16 5 73 (expand w6)
def w5 := cached stage5 z5
def z4 : Nat := '''+blob(data['b4'])+'''
def stage4 := sharedBroad 16 4 73 (expand w5)
def w4 := cached stage4 z4
def z3 : Nat := '''+blob(data['b3'])+'''
def stage3 := sharedBroad 16 3 73 (expand w4)
def w3 := cached stage3 z3
def z2 : Nat := '''+blob(data['b2'])+'''
def stage2 := sharedBroad 16 2 73 (expand w3)
def w2 := cached stage2 z2
def zU16 : Nat := '''+blob(data['u16'])+'''
def stageU16 := sharedBroad 16 1 73 (expand w2)
def wU16 := cached stageU16 zU16
def zU32 : Nat := '''+blob(data['u32'])+'''
def stageU32 := sharedBroad 32 1 73 (expand w2)
def wU32 := cached stageU32 zU32
def zU64 : Nat := '''+blob(data['u64'])+'''
def stageU64 := sharedBroad 64 1 73 (expand w2)
def wU64 := cached stageU64 zU64
end Alias29.PairLite.Tape.P2Kernel
''')
Path('Uniform2754PairedHighBoundary.lean').write_text('''import Uniform2754PairedHighFast
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Paired _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 550000
def z1 (u : ℕ) :=\x20
  if u = 16 then '''+blob(data['u16'])+''' else
  if u = 32 then '''+blob(data['u32'])+''' else
  '''+blob(data['u64'])+'''

def g1 (u : ℕ) := Tape.broad registered u 1 73 (Tape.expand (Tape.wideRoll registered 16 73 9))
def boundary (u : ℕ) :=
  let B := Tape.expand (cached (g1 u) (z1 u))
  let x := fun f k => fastCharge registered u 0 B false f k 0
  _root_.Alias29.FastRows.acc (fun k => _root_.Alias29.PairLite.choose 73 k * ((u-1)^(73-k) *
    max (x 0 k) (x 1 k))) 74

theorem boundaryEq (u : ℕ) (h : hits (g1 u) (z1 u) = true) : boundary u = widePrice u 73 := by
  simp only [boundary,exactCache h,fastEq]
  rfl

theorem width16 : boundary 16 ≤ common 0 * 16^73 := by decide +kernel
theorem width32 : boundary 32 ≤ common 1 * 32^73 := by decide +kernel
theorem width64 : boundary 64 ≤ common 2 * 64^73 := by decide +kernel

def WideMiddle := ∀ k : Fin 3, hits (g1 (Event.width k)) (z1 (Event.width k)) = true
theorem finalWide (h : WideMiddle) : WideChecks := by
  intro k
  rw [← boundaryEq _ (h k)]
  fin_cases k
  · exact width16
  · exact width32
  · exact width64
#print axioms finalWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
''')
Path('Uniform2754PairedHighTerminal.lean').write_text('''import Uniform2754PairedHighBroad
import Alias29FastTerminalEq
namespace Alias29.PairLite.Tape.P2
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 500000

def read (z f k : ℕ) := (z >>> (208 * (3*k + f))) % 2^208
def hits (g : Wide) (z : ℕ) := (List.range 74).all (fun k =>
  (List.range 3).all (fun f => decide (g f k = read z f k)))
def cached (g : Wide) (z : ℕ) : Wide := fun f k =>
  if f<3 ∧ k<74 then read z f k else g f k

theorem exactCache {g : Wide} {z : ℕ} (h : hits g z = true) : cached g z = g := by
  funext f k
  unfold cached
  split
  · rename_i p
    have e := List.all_eq_true.mp h k (List.mem_range.mpr p.2)
    exact (of_decide_eq_true (List.all_eq_true.mp e f (List.mem_range.mpr p.1))).symm
  exact rfl

def z11 : ℕ := '''+blob(data['b11'])+'''
def g11 := compress (memo (fastFinish 73))
theorem terminalHit : hits g11 z11 = true := by decide +kernel
def w11 := cached g11 z11
theorem terminalExact (A : Cells) : w11 = wideRoll A 16 73 0 := by
  rw [w11,exactCache terminalHit,g11,memoEq,fastFinishEq]
  rfl
#print axioms terminalExact
end Alias29.PairLite.Tape.P2
''')
Path('Uniform2754PairedHighProbe.lean').write_text('''import Uniform2754PairedHighFast
namespace Alias29.PairLite.Tape.P2
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 700000
def z10 : ℕ := '''+blob(data['b10'])+'''
def g10 := fastBroad 16 10 73 (expand w11)
def blockHit (g : Wide) (z lo n : ℕ) :=
  (List.range n).all fun t => (List.range 3).all fun f =>
    decide (g f (lo+t) = read z f (lo+t))
theorem blockProof {g : Wide} {z lo n : ℕ}
    (h : blockHit g z lo n = true) (k f : ℕ) (hk : lo ≤ k) (hl : k < lo+n) (hf : f < 3) :
    g f k = read z f k := by
  have b := List.all_eq_true.mp h (k-lo) (List.mem_range.mpr (by omega))
  have c := of_decide_eq_true (List.all_eq_true.mp b f (List.mem_range.mpr hf))
  rwa [Nat.add_sub_of_le hk] at c
theorem g10Eq : g10 = wideRoll registered 16 73 1 := by
  rw [g10,fastBroadEq,terminalExact registered];rfl
theorem hit0f0 : (List.range 1).all (fun t => decide (g10 0 (0+t) = read z10 0 (0+t))) = true := by decide +kernel
#print axioms hit0f0
theorem hit0f1 : (List.range 1).all (fun t => decide (g10 1 (0+t) = read z10 1 (0+t))) = true := by decide +kernel
#print axioms hit0f1
theorem hit0f2 : (List.range 1).all (fun t => decide (g10 2 (0+t) = read z10 2 (0+t))) = true := by decide +kernel
#print axioms hit0f2
theorem exact0 (k f : ℕ) (hk : 0 ≤ k) (hl : k < 1) (hf : f < 3) :
    wideRoll registered 16 73 1 f k = read z10 f k := by
  rw [← g10Eq]
  have h : k - 0 ∈ List.range 1 := List.mem_range.mpr (by omega)
  interval_cases f
  · have c := of_decide_eq_true (List.all_eq_true.mp hit0f0 _ h)
    rwa [Nat.add_sub_of_le hk] at c
  · have c := of_decide_eq_true (List.all_eq_true.mp hit0f1 _ h)
    rwa [Nat.add_sub_of_le hk] at c
  · have c := of_decide_eq_true (List.all_eq_true.mp hit0f2 _ h)
    rwa [Nat.add_sub_of_le hk] at c
end Alias29.PairLite.Tape.P2
''')
Path('Uniform2754PairedHighKernel.lean').write_text('''import Alias29ContactsPairRegistry
import Alias29ContactsPairTapeColumn
import Alias29FastTerminal
namespace Alias29.PairLite.Tape.P2Kernel
open FastRows
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 700000
abbrev Wide := Nat → Nat → Nat
def expand (F : Wide) : Rates := fun _ f k _ _ _ => F f k
def compress (B : Rates) : Wide := fun f k => B true f k 0 0 0
def read (z f k : Nat) := (z >>> (208 * (3*k + f))) % 2^208

def cached (g : Wide) (z : Nat) : Wide := fun f k =>
  if f<3 ∧ k<74 then read z f k else g f k


def z11 : Nat := '''+blob(data['b11'])+'''
def g11 := compress (memo (fastFinish 73))

def w11 := cached g11 z11

def reducedGain (B : Rates) (f : Nat) : Gain := fun o t s =>
  let g := if o then 2 else if f≠0 ∨ t=2 then 1 else 0
  guarded B true g s 0 0 0


def fastCharge (A : Cells) (u b : Nat) (B : Rates) (w : Bool) (f k d : Nat) :=
  let g := reducedGain B (if f=2 then 1 else f)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := capital A u b k d w i
  if cap=0 then 0 else
  if cap * acc (flat g) m < 2^s then
    let p := slab A u b k d w i * forward s (flat g) m
    roundUp (field s p (m-1)) (unit b (k+d))
  else slabPay A u b k d w i g 0


def fastBroad (u b q : Nat) (B : Rates) (f k : Nat) :=
  let n := q-k
  let R := 1+broadMass n 1 1
  bottom 2048 (fun d => (broadMass n R 0 / R^d % R) * fastCharge registered u b B true f k d) n

def z10 : Nat := '''+blob(data['b10'])+'''
def g10 := fastBroad 16 10 73 (expand w11)

end Alias29.PairLite.Tape.P2Kernel
''')
