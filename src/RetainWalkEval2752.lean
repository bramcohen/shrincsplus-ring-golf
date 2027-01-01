import Uniform2754ChainRadiusProofJointShiftLightTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

/-- Primitive summation avoids constructing a finite set in each cell. -/
def addRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addRange f n + f n

theorem addRange_eq (f : ℕ → ℕ) (n : ℕ) :
    addRange f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [addRange]
  | succ n ih => rw [addRange, ih, sum_range_succ]

def pay (a b : ℕ) := if a = 0 then 0 else a*b

theorem pay_eq (a b : ℕ) : pay a b = a*b := by
  unfold pay
  split
  · subst a
    exact (zero_mul b).symm
  · rfl

/-- Reduce each coordinate before applying the continuation. Different paths
leading to the same window can then share the reduced application. -/
def withValue (n : ℕ) (f : ℕ → ℕ) :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem withValue_eq (n : ℕ) (f : ℕ → ℕ) : withValue n f = f n := by
  cases n <;> rfl

def applyWindow (f : Window → ℕ) (w : Window) :=
  withValue w.k fun k => withValue w.x fun x =>
  withValue w.y fun y => withValue w.z fun z =>
  withValue w.tx fun tx => withValue w.ty fun ty => withValue w.tz fun tz =>
  f ⟨k,x,y,z,tx,ty,tz⟩

theorem applyWindow_eq (f : Window → ℕ) (w : Window) : applyWindow f w = f w := by
  simp only [applyWindow, withValue_eq] <;> rfl

def evalBill (C u b q k : ℕ) (i j : Bool) (M : ℕ → ℕ) (n : ℕ) (h : Bool) (t : Fin 4) :=
  if n ≤ C then
    addRange (fun e => pay (M (lane q n e)) (quickLane u b k e (n-e) i j h t 1363)) (n+1)
  else
    addRange (fun e => pay (M (lane q n e))
      (broadMatrix u b e (n-e) (2^1363) 1 0 i j h t.val)) (n+1) *
        Paired.Duty.Numeric.stretch b (2^1363) k

theorem evalBill_eq (C u b q : ℕ) (w : Window) (i j : Bool)
    (M : ℕ → ℕ) (n : ℕ) (h : Bool) (t : Fin 4) :
    evalBill C u b q w.k i j M n h t = billVector C u b q w i j M n h t 1363 := by
  simp only [evalBill, addRange_eq, pay_eq, billVector, rawGroup]

def evalTag (q c : ℕ) (w : Window) (F : Window → ℕ) (t : Fin 4) (A : ℕ) :=
  if A = 0 then 0 else
    addRange (fun s => pay (_root_.AgeWords.read 1363 s A)
      (applyWindow F (Paired.Duty.fullStep w q c s (if s=c then 0 else t.val)))) (c+1)

theorem evalTag_eq (q c : ℕ) (w : Window) (F : Window → ℕ) (t : Fin 4) (A : ℕ) :
    evalTag q c w F t A = ∑ s ∈ range (c+1),
      _root_.AgeWords.read 1363 s A * F (Paired.Duty.fullStep w q c s (if s=c then 0 else t.val)) := by
  by_cases h : A = 0
  · subst A
    simp [evalTag, _root_.AgeWords.read, Nat.shiftRight_eq_div_pow]
  · simp only [evalTag, if_neg h, addRange_eq, pay_eq, applyWindow_eq]

def evalTags (f : Fin 4 → ℕ) := f 0 + f 1 + f 2 + f 3

theorem evalTags_eq (f : Fin 4 → ℕ) : evalTags f = ∑ t, f t :=
  (Fin.sum_univ_four f).symm

def evalCost (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    let part := fun h => evalTags (fun t => evalTag q (w.k+n) w (F h true) t
      (evalBill C u b q w.k i j M n h t))
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * (part true + part false)
  else 0

theorem evalCost_eq (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :
    evalCost C u b q w i j M F n = vectorCost C u b q w i j M F n := by
  unfold evalCost vectorCost
  split
  · apply congrArg ((den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * ·)
    conv_rhs => rw [sum_comm, Fintype.sum_bool]
    simp only [evalTags_eq, evalTag_eq, evalBill_eq]
    exact congrArg₂ Nat.add sum_comm sum_comm
  · rfl

def evalWalk (C u q : ℕ) (F : Paired.Duty.Numeric.Kernel) : ℕ → Paired.Duty.Numeric.Kernel
  | 0 => F
  | m+1 => fun i j w =>
    let b := 7-(m+1)
    addRange (evalCost C u b q w i j (incomingWord u b q w) (evalWalk C u q F m)) (q+1)

theorem evalWalk_eq (C u q : ℕ) (F : Paired.Duty.Numeric.Kernel) (m : ℕ) :
    evalWalk C u q F m = walk C u q F m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i j w
    simp only [evalWalk, walk, addRange_eq, ih, evalCost_eq]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
