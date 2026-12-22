import Uniform2754ChainWarmProofTraceBulkPlace
import Uniform2754ChainWarmProofTraceBulkMat
namespace WarmCore.Intake.Light.Bulk
open Token
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 65536

theorem pick (f : Nat → Nat) (j n : Nat) :
    addN (fun i => if j=i then f i else 0) n = if j < n then f j else 0 := by
  induction n with
  | zero => simp [addN]
  | succ n ih =>
    rw [addN,ih]
    by_cases h : j=n
    · subst j; simp
    by_cases lt : j<n
    · simp [h,lt,show j<n+1 by omega]
    simp [h,lt,show ¬j<n+1 by omega]

def word (R : Nat) (f : Nat → Nat) (n : Nat) := addN (fun i => f i * R^i) n

theorem word_ok (f : Nat → Nat) (j n : Nat) :
    Place j (word large f n) (if j < n then f j else 0) (word 1 f n) := by
  rw [←pick]
  have one (i : Nat) : (1:Nat)^i = 1 := by induction i <;> simp_all [Nat.pow_succ]
  simp only [word,one,Nat.mul_one]
  exact Place.sum n _ _ _ fun i _ => Place.single j i (f i)

def table (R : Nat) (V : Cube) (l n : Nat) :=
  Flow.atNat l fun l => Flow.atNat n fun n =>
    word R (top V l n) (l+n+1)

def row (R q : Nat) (V : Cube) (low l : Nat) :=
  Flow.atNat l fun l =>
    addN (fun h => addN (fun y =>
      if h+y < 26 ∧ low ≤ l+(h+y) then share (q-l) h y * table R V l (h+y)
      else 0) (q-l-min (q-l) 2+1)) (min (q-l) 2+1)

def applyRows (R q : Nat) (V : Cube) (low : Nat) (w : Nat → Nat) :=
  addN (fun l => w l * row R q V low l) (q+1)

def project (q : Nat) (V : Cube) (low : Nat) (w : Nat → Nat) (j : Nat) :=
  addN (fun l => addN (fun h => addN (fun y =>
    if h+y < 26 ∧ j ≤ l+(h+y) then
      w l * share (q-l) h y * (if low ≤ l+(h+y) then top V l (h+y) j else 0)
    else 0) (q-l-min (q-l) 2+1)) (min (q-l) 2+1)) (q+1)

theorem distribute (w : Nat) (f : Nat → Nat) (n : Nat) :
    w * addN f n = addN (fun i => w * f i) n := by
  induction n with
  | zero => simp [addN]
  | succ n ih => rw [addN,Nat.mul_add,ih,addN]

theorem projected (q : Nat) (V : Cube) (low : Nat) (w : Nat → Nat) (j : Nat) :
    Place j (applyRows large q V low w) (project q V low w j) (applyRows 1 q V low w) := by
  unfold applyRows project
  apply Place.sum
  intro l _
  simp only [row,Flow.atNat_eq,distribute]
  apply Place.sum
  intro h _
  apply Place.sum
  intro y _
  by_cases ht : h+y < 26
  · by_cases hl : low ≤ l+(h+y)
    · simp only [ht,hl,table,Flow.atNat_eq,true_and,if_true,←Nat.mul_assoc]
      have a := (word_ok (top V l (h+y)) j (l+(h+y)+1)).scale (w l * share (q-l) h y)
      by_cases hj : j ≤ l+(h+y)
      · simpa only [if_pos hj,if_pos (show j < l+(h+y)+1 by omega)] using a
      · simpa only [if_neg hj,if_neg (show ¬ j < l+(h+y)+1 by omega),Nat.mul_zero] using a
    simp only [hl,and_false,if_false,Nat.mul_zero,ite_self]
    exact Place.zero _
  simp only [ht,false_and,if_false,Nat.mul_zero]
  exact Place.zero _

def fits (q : Nat) (V : Cube) (low : Nat) (w : Nat → Nat) :=
  decide (applyRows 1 q V low w < large)

theorem projection_eq (q : Nat) (V : Cube) (w : Nat → Nat) (j : Nat)
    (h : fits q V 0 w = true) :
    Bits.part 1024 (applyRows large q V 0 w) j = projection q 26 V w j := by
  rw [(projected q V 0 w j).read (of_decide_eq_true h)]
  simp only [project,projection,Nat.zero_le,if_true]

theorem spill_eq (q : Nat) (V : Cube) (w : Nat → Nat) (j : Nat)
    (h : fits q V 10 w = true) :
    (if q ≤ 9 then 0 else Bits.part 1024 (applyRows large q V 10 w) j) = spill q V w j := by
  rw [(projected q V 10 w j).read (of_decide_eq_true h)]
  rfl

#print axioms projection_eq
#print axioms spill_eq
end WarmCore.Intake.Light.Bulk
