import SourceAgeSum2752
import SourceBlockDigit2752

/-! SourceOldAge2752.md. -/
namespace RetainPacked2752.AgeRows
set_option autoImplicit false
set_option maxHeartbeats 1000000
open RetainBatch2752

def oldBatch (i : Bool) (w : State) (weights : Nat → Mass) : Nat → Batch Output
  | 0 => []
  | z+1 =>
    let put := fun t m => ((i, {w with z := z, tz := t}),m)
    let a := weights z
    let rest := oldBatch i w weights z
    put 0 a.zero :: (if z = 0 then rest else
      put 1 a.one :: put 2 a.two :: put 3 a.three :: rest)

def ageWord (w : State) (u b q : Nat) (weights : Nat → Mass) (R : Nat) :=
  let H := R^(q+1)
  let v := 2*(den u b/4096)
  secondPart w u b R H * (oldest (1+v*(R+H)) v
    (1+num u b*(R+H)) weights (q-w.k-w.x-w.y)).read R

def ageDigits (w : State) (u b q : Nat) (weights : Nat → Mass) :=
  let h := (ageWord w u b q weights 1).log2+1
  let A := ageWord w u b q weights (2^h)
  fun r => read h r A

theorem value_oldBatch (i : Bool) (w : State) (weights : Nat → Mass) (n : Nat)
    (F : State → Nat) :
    value (fun x => F x.2) (oldBatch i w weights n) =
      add (fun z => combine (weights z) z (fun t => F {w with z := z, tz := t})) n := by
  induction n with
  | zero => rfl
  | succ z ih =>
    rw [oldBatch,add,← ih]
    simp only [combine]
    split <;> simp only [value] <;> ac_rfl

theorem ageWord_eq (i : Bool) (w : State) (u b q : Nat) (weights : Nat → Mass) (R : Nat) :
    ageWord w u b q weights R =
      Pool.readBlock u b q (oldBatch i w weights (q-w.k-w.x-w.y+1)) R := by
  rw [Pool.readBlock,value_oldBatch i w weights _ (fun s => blockMass s u b q R (R^(q+1)))]
  exact (blockTags_sum w u b q R (R^(q+1)) weights).symm

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
  (packed_digit)

theorem ageDigits_eq (i : Bool) (w : State) (u b q : Nat) (weights : Nat → Mass) (r : Nat) :
    ageDigits w u b q weights r =
      value (fun x => incoming u b q x.2 r) (oldBatch i w weights (q-w.k-w.x-w.y+1)) := by
  let xs := oldBatch i w weights (q-w.k-w.x-w.y+1)
  let h := (ageWord w u b q weights 1).log2+1
  have ev (R : Nat) : (Pool.total u b q xs).eval R = ageWord w u b q weights R := by
    rw [Pool.total_eval]
    exact (ageWord_eq i w u b q weights R).symm
  have bound : (Pool.total u b q xs).eval 1 < 2^h := by
    rw [ev]
    exact Nat.lt_log2_self
  have a := packed_digit r _ _ bound
  rw [ev, ← pow_mul (2 : Nat) h r, ← Nat.shiftRight_eq_div_pow] at a
  have p := packed_digit r (1+(Pool.total u b q xs).eval 1) (Pool.total u b q xs) (by omega)
  simp only [Pool.total_eval] at p
  exact a.trans (p.symm.trans (Pool.pooled_eq u b q xs r))

#print axioms oldBatch
#print axioms ageWord
#print axioms ageDigits
#print axioms value_oldBatch
#print axioms ageWord_eq
#print axioms ageDigits_eq
end RetainPacked2752.AgeRows
