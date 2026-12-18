import Alias29Tail
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct CountCert Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def unscaled (f : ℕ → ℚ) (t : Fin 3) :=
  ∑ i ∈ range 98, common t (i+1) * f (i+1)

theorem heavySingle (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (hw : w ∈ tightTable)
    (t : Fin 3) (V : ℚ) (hl : Zm ≤ V) (hu : V ≤ Z)
    (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i) (empty : ∀ i, i ≤ 28 → f i = 0)
    (a : ℚ) (ha : 0 ≤ a) (hc : ∀ i, 98 < i → f i ≤ a) :
    single (Reweighted.rate V t) f (2^40+w.cap) 0 ≤
      r*r*unscaled f t + a*((↑(2^40+w.cap : ℕ):ℚ)*Reweighted.rate V t)^99/ Nat.factorial 99 := by
  have hp := (Reweighted.control hl hu t).1
  refine (tail _ hp f _ 98 a ha hc).trans (add_le_add_left ?_ _)
  rw [sum_range_succ',empty 0 (by decide),mul_zero,add_zero,unscaled,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  by_cases he : i+1 ≤ 28
  · rw [empty _ he,mul_zero,mul_zero]
  have h98 := mem_range.mp hi
  exact mul_le_mul_of_nonneg_right ((phys w hw t _ (by omega) hl hu).trans
    (large w r h t _ (by omega) (by omega))) (nn _)

def scale : ℚ := acc * 2^127
def biggest : ℚ := 828 / 29 / Zm
def remainder : ℚ := ((1171273575673:ℚ)*biggest)^99 / Nat.factorial 99
theorem tailPrice : scale*remainder ≤ 1/10^16 := by decide +kernel
theorem tailBound (w : Row) (hw : w ∈ tightTable) (t : Fin 3) (V : ℚ)
    (hl : Zm ≤ V) (hu : V ≤ Z) :
    ((↑(2^40+w.cap : ℕ):ℚ)*Reweighted.rate V t)^99 / Nat.factorial 99 ≤ remainder := by
  have h1 : Reweighted.rate V t ≤ biggest := by
    refine le_trans (div_le_div_of_nonneg_left (Reweighted.slotPos t)
      (by decide +kernel : (0:ℚ) < Zm) hl) ?_
    fin_cases t <;> decide +kernel
  have h2 : (↑(2^40+w.cap : ℕ):ℚ) ≤ 1171273575673 := by
    simp only [tightTable,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (Reweighted.control hl hu t).1.lo)
    (mul_le_mul h2 h1 (Reweighted.control hl hu t).1.lo (by norm_num)) _) (Nat.cast_nonneg _)
#print axioms heavySingle
#print axioms tailPrice
#print axioms tailBound
end
end Short2755.Primary.RootGame.Alias29.Load
