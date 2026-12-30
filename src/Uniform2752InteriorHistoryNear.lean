import Uniform2752InteriorHistoryTape
import Uniform2752InteriorBandMixShape

/-! A fixed orientation is a permutation of target words. The first
true bit ignores later bits. If all are false, one helper bit
distinguishes the two equally weighted alternatives. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law.Near
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def oriented (b : Bool) (n : ℕ) : Bits n ≃ Bits n where
  toFun w i := decide (w i = b)
  invFun w i := decide (w i = b)
  left_inv w := by funext i; cases b <;> cases w i <;> rfl
  right_inv w := by funext i; cases b <;> cases w i <;> rfl

def seen (i : ℕ) : Bits (i+1) := fun j => decide (j.val = i)

def free {z i : ℕ} (h : i ≤ z) (w : Bits (z+1)) :=
  (fun j : Fin (i+1) => w (Fin.castLE (Nat.succ_le_succ h) j)) = seen i

theorem free_probability {z i : ℕ} (h : i ≤ z) (b : Bool) :
    avg (fun w => if free h (oriented b (z+1) w) then (1 : ℚ) else 0) = 1 / 2^(i+1) := by
  let f := Fin.castLE (Nat.succ_le_succ h)
  have inj : Function.Injective f := fun x y e => Fin.ext (congrArg Fin.val e)
  exact (avg_transport (oriented b (z+1))
    (fun w => if free h w then (1 : ℚ) else 0)).trans
    ((avg_restrict f inj (fun w => if w = seen i then (1 : ℚ) else 0)).trans
      (avg_prescribed (seen i)))

theorem endpoint_probability (z : ℕ) (b helper : Bool) :
    avg (fun p : Bits (z+1) × Bool =>
      if oriented b (z+1) p.1 = (fun _ => false) ∧ p.2 = helper then (1 : ℚ) else 0) =
      1 / 2^(z+2) := by
  rw [avg_prod]
  have eq (w : Bits (z+1)) :
      avg (fun a : Bool => if oriented b (z+1) w = (fun _ => false) ∧ a = helper
        then (1 : ℚ) else 0) =
      (if oriented b (z+1) w = (fun _ => false) then (1 : ℚ) else 0) / 2 := by
    by_cases h : oriented b (z+1) w = (fun _ => false) <;> simp [h,avg]
  simp_rw [eq]
  have base := (avg_transport (oriented b (z+1))
    (fun w => if w = (fun _ => false) then (1 : ℚ) else 0)).trans
      (avg_prescribed (n := z+1) (fun _ => false))
  unfold avg at base ⊢
  rw [← sum_div,div_right_comm,base,div_div,pow_succ _ (z+1)]

theorem free_units (i : ℕ) (hi : i ≤ 5) :
    (1 : ℚ) / 2^(i+1) = (2:ℚ)^(6-i) / 128 := by
  interval_cases i <;> norm_num

theorem endpoint_units (z : ℕ) (hz : z ≤ 5) :
    (1 : ℚ) / 2^(z+2) = (2:ℚ)^(5-z) / 128 := by
  interval_cases z <;> norm_num

theorem total_units (z : ℕ) (hz : z ≤ 5) :
    (∑ i ∈ range (z+1), 2^(6-i)) + 2*2^(5-z) = (128 : ℕ) := by
  interval_cases z <;> decide +kernel

#print axioms free_probability
#print axioms endpoint_probability
#print axioms free_units
#print axioms endpoint_units
#print axioms total_units
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law.Near
