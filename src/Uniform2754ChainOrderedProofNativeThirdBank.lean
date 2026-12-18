import Uniform2754ChainOrderedProofNativeRateBook
import Uniform2754ChainPrefixProofThirdPropose
namespace Proposal2754
open _root_.Alias29.PairLite _root_.Alias29.FastRows
set_option maxHeartbeats 200000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 500000

/-- Charge only the requested maximum center degree. All proposals are kernel checked. -/
def lineCap (X M N e l R T : Nat) (i f neg : Bool) (x y z : Nat) :=
  let v := line3 X M e l R 0 i f neg x y z
  if v=0 then 0 else
    let cnt := Memo.countAt X
    let s := (if 8≤x then 16200 else 0) + (if 8≤y then 4*cnt x 8 8 8 else 0) + 2*cnt x y z 8*R
    v*series (s*T) (N-(e+l))

elab "thirdCap " nn:num en:num ln:num ix:num fx:num nx:num w:num : term => do
  let X := packed 8
  let M := _root_.Alias29.FastEnd.projectAll 8
  let charge := fun R T =>
    let f := lineCap X M nn.getNat en.getNat ln.getNat R T (ix.getNat==1) (fx.getNat==1) (nx.getNat==1)
    acc (fun x => acc (fun y => acc (f x y) 8) 9) 9
  let base := charge 1 1 + 1
  return Lean.mkNatLit (if w.getNat=0 then base else charge base (base^(nn.getNat+1)))
end Proposal2754

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Triple
open Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

/-- Both signed rate polynomials, packed over every admissible follower count. -/
structure Bundle (N : ℕ) where
  e : ℕ
  l : ℕ
  i : Bool
  get : Bool → Bool → ℕ × ℕ
  saved : ∀ f neg, get f neg=Third.record 8 (N-(e+l)) neg e l i f

variable {N : ℕ}

def take (D : Bundle N) (k : ℕ) (f neg : Bool) (s : ℕ) :=
  if s≤N then
    let (X,Z) := D.get f neg
    ((Z / (X^(N+1))^k) % X^(N+1)) / X^s % X
  else 0

theorem takeEq (D : Bundle N) (k : ℕ) (h : k+D.e+D.l≤N) (f neg : Bool) (s : ℕ) :
    take D k f neg s = shortThird k D.e D.l s D.i f neg := by
  rw [←shortThirdEq,take]
  split
  · next hs =>
    rw [←jointRead 8 2 k (N-(D.e+D.l)) neg D.e D.l D.i f (by decide) (by decide)
      (by omega) s (by omega)]
    have eq := Third.recordEq 8 (N-(D.e+D.l)) neg D.e D.l D.i f
    have a := congrArg Prod.fst eq
    have d := congrArg Prod.snd eq
    simp only [Prod.fst,Prod.snd] at a d
    simp only [readShort,D.saved,a,d,Kernel.unpackAt,show N-(D.e+D.l)+D.e+D.l+1=N+1 by omega]
  exact (absentDigit _ _ _ _ _ _ _ (by omega)).symm

def row (D : Bundle N) (k : ℕ) (h : k+D.e+D.l≤N) : Row 2 where
  k := k
  i := D.i
  e := D.e
  l := D.l
  prices := fun f s => take D k f false s.val - take D k f true s.val
  exactAt := by
    intro f s
    rw [takeEq D k h,takeEq D k h]
    rfl

def rows (deck : ℕ → ℕ → Bool → Option (Bundle N)) : Rows 2 := fun k i e l =>
  match deck e l i with
  | none => none
  | some D => if h : k+D.e+D.l≤N then some (row D k h) else none

def save (N e l : ℕ) (i : Bool) (a b c d : ℕ × ℕ)
    (ha : a=Third.record 8 (N-(e+l)) false e l i false)
    (hb : b=Third.record 8 (N-(e+l)) true e l i false)
    (hc : c=Third.record 8 (N-(e+l)) false e l i true)
    (hd : d=Third.record 8 (N-(e+l)) true e l i true) : Bundle N where
  e := e
  l := l
  i := i
  get := fun f neg => if f then if neg then d else c else if neg then b else a
  saved := by
    intro f neg
    cases f <;> cases neg
    · exact ha
    · exact hb
    · exact hc
    · exact hd
macro "storedRate " n:num e:num l:num i:num f:num x:num : term =>
  `((thirdCap $n $e $l $i $f $x 0, thirdCap $n $e $l $i $f $x 1))
macro "thirdGroup " n:num e:num l:num i:num : term =>
  `(save $n $e $l (decide ($i = 1)) (storedRate $n $e $l $i 0 0) (storedRate $n $e $l $i 0 1)
    (storedRate $n $e $l $i 1 0) (storedRate $n $e $l $i 1 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Triple
