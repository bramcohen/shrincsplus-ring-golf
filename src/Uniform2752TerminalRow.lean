import Uniform2754ChainRadiusProofJointShiftLightSixRun

/-! Exact finite exit rows for the Terminal tariff at arbitrary load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset
namespace Reuse.Later.Six

set_option autoImplicit false
set_option maxHeartbeats 950000

def exits (q : ℕ) : Finset (Bool × ℕ) := univ ×ˢ range (q+1)

def unitFee (t : Bool × ℕ) : CountFee :=
  fun a s => if (a,s) = t then 1 else 0

def terminalRow (u b q : ℕ) (h : Bool) (w : Paired.Window) (t : Bool × ℕ) :=
  countRun u b q (unitFee t) h w

theorem fee_exits (q : ℕ) (F : CountFee) (a : Bool) (s : ℕ) (hs : s ≤ q) :
    (∑ t ∈ exits q, unitFee t a s * F t.1 t.2) = F a s := by
  have hm : (a,s) ∈ exits q := mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le hs)⟩
  rw [sum_eq_single_of_mem (a,s) hm]
  · simp [unitFee]
  · intro t _ ht
    simp [unitFee, Ne.symm ht]

theorem dot_exits (u b q k n e : ℕ) (i j : Bool) (F : CountFee)
    (hk : k+n ≤ q) :
    dot u b k n e i j F =
      ∑ t ∈ exits q, dot u b k n e i j (unitFee t) * F t.1 t.2 := by
  simp only [dot, sumTo_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hsq := le_trans (Nat.le_of_lt_succ (mem_range.mp hs)) hk
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, fee_exits q F _ s hsq]

theorem line_exits (u b q : ℕ) (w : Paired.Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) :
    lineCost u b q w i j M F n =
      ∑ t ∈ exits q, lineCost u b q w i j M (unitFee t) n * F t.1 t.2 := by
  by_cases h : w.k + w.x + n ≤ q
  · have hk : w.k+n ≤ q := by omega
    simp only [lineCost, if_pos h, sumTo_eq, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp only [mul_assoc, ← mul_sum, dot_exits u b q w.k n e i j F hk]
  · simp [lineCost, h]

theorem terminalRow_eq (u b q : ℕ) (F : CountFee) (h : Bool) (w : Paired.Window) :
    countRun u b q F h w =
      ∑ t ∈ exits q, terminalRow u b q h w t * F t.1 t.2 := by
  simp only [terminalRow, countRun, sumTo_eq, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => line_exits u b q w h true _ F n

#print axioms fee_exits
#print axioms dot_exits
#print axioms line_exits
#print axioms terminalRow_eq

end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
