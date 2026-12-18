import Uniform2754ChainRadiusProofJointShiftPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000


def advanceUnit (u b q R : ℕ) := (den u b)^q * (8 * scale b q * R)

def advanceFee (u b q : ℕ) (w : Window) (i j : Bool) (F : Kernel) :=
  ∑ r ∈ range ((q+1)^2),
    let e := r%(q+1)
    let l := r/(q+1)
    let n := fun a : Bool => if a then l else e
    let k := w.k+e+l
    let z := _root_.Alias29.Radix.unpack (Duty.RefinedGate.capBase w u b q) (Duty.RefinedGate.capCode w u b q) r
    if w.k+w.x+e+l ≤ q then
      z * (den u b)^(q-(e+l)) * (16*radix b)^(q-k) * sharedAmount u b q w i j n F
    else 0

theorem rescale (u q b k e l z x R : ℕ) (h : k+e+l ≤ q) (hd : 0 < den u b) (hb : 0 < radix b) :
    (z:ℚ) / (den u b:ℚ)^(e+l) * ((x:ℚ) / ((8 * scale b (k+e+l) * R:ℕ):ℚ)) =
      ((z * (den u b)^(q-(e+l)) * (16*radix b)^(q-(k+e+l)) * x:ℕ):ℚ)/(advanceUnit u b q R:ℚ) := by
  unfold advanceUnit scale
  push_cast
  have h1 : (den u b:ℚ)^q = (den u b:ℚ)^(q-(e+l))*(den u b:ℚ)^(e+l) := by
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have h2 : (16*(radix b:ℚ))^(q+1) =
      (16*(radix b:ℚ))^(q-(k+e+l))*(16*(radix b:ℚ))^(k+e+l+1) := by
    rw [←pow_add,←add_assoc,Nat.sub_add_cancel h]
  rw [h1,h2]
  by_cases zR : R=0
  · simp [zR]
  have pos : 0 < R := Nat.pos_of_ne_zero zR
  field_simp

theorem advanceEq (u b q R : ℕ) (w : Window) (i j : Bool) (F : Kernel)
    (hd : 0 < den u b) (hb : 0 < radix b) :
    TaggedTransfer.charge u b q w i j (toScalar R F) =
      (advanceFee u b q w i j F:ℚ)/(advanceUnit u b q R:ℚ) := by
  simp only [TaggedTransfer.charge,row,TaggedTransfer.tariff,advanceFee,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun r _ => ?_
  split
  · rename_i h
    let e := r%(q+1)
    let l := r/(q+1)
    let n := fun a : Bool => if a then l else e
    rw [sharedEqN,max_eq_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact rescale u q b w.k e l _ _ R (by unfold e l;omega) hd hb
  simp

#print axioms advanceEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
