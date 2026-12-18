import Uniform2754ChainScalarProofLayout
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section

theorem egBinom (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ h ∈ range n, eg x h * ∑ i ∈ range (h+1), (h.choose i:ℚ)*f i (h-i)) =
    ∑ i ∈ range n, eg x i * ∑ j ∈ range (n-i), eg x j * f i j := by
  simp only [mul_sum]
  rw [←triangular n (fun i j => eg x i * (eg x j * f i j))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : (h.factorial : ℚ) = h.choose i * (i.factorial : ℚ) * (h-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi').symm
  have cp : (0 : ℚ) < h.choose i := by exact_mod_cast Nat.choose_pos hi'
  unfold eg
  rw [e, show x^h = x^i*x^(h-i) by rw [←pow_add,Nat.add_sub_of_le hi']]
  field_simp

def terminal (d i l : ℕ) :=
  ∑ a ∈ range 5, (i.choose a:ℚ) *
    ∑ b ∈ range (l+1), (l.choose b:ℚ) *
      (if a+b ≤ 4 then merged a b * (polyPrice (l-b) d:ℚ) else 0)

theorem terminalNN (d i l : ℕ) : 0 ≤ terminal d i l := by
  unfold terminal merged
  apply sum_nonneg
  intro a _
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro b _
  split <;> positivity

theorem guardCost (d i n : ℕ) (hn : n ≤ 78) :
    (∑ l ∈ range n, eg x l * terminal d i l) ≤ (1/25:ℚ)^d * guard i := by
  have hx := xp
  have helper (N : ℕ) (hN : N ≤ 78) :
      (∑ j ∈ range N, eg x j * (polyPrice j d:ℚ)) ≤ (1/25:ℚ)^d := by
    apply le_trans _ (layoutWays d N hN)
    apply sum_le_sum
    intro j _
    rw [eg,polyPrice,←waysEq8 j d j le_rfl,Nat.cast_mul]
    apply le_of_eq
    field_simp
  rw [guard_eq,mul_sum]
  unfold terminal
  simp_rw [mul_sum (range 5)]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  simp_rw [mul_left_comm (eg x _) (i.choose a:ℚ),←mul_sum]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [egBinom n (fun b j => if a+b ≤ 4 then merged a b * (polyPrice j d:ℚ) else 0),mul_sum]
  apply le_trans (b:=∑ b ∈ range n, if b < 5-a then (1/25:ℚ)^d * (merged a b * x^b / b.factorial) else 0)
  · apply sum_le_sum
    intro b _
    by_cases h : a+b ≤ 4
    · simp only [h,if_true,show b < 5-a by omega]
      simp_rw [mul_left_comm (eg x _) (merged a b),←mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (helper (n-b) (by omega))
        (show 0 ≤ merged a b by unfold merged; positivity)) (egNN b))
      unfold eg
      exact le_of_eq (by ring)
    simp [h,show ¬ b < 5-a by omega]
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun b hb => mem_range.mpr (mem_filter.mp hb).2
  intro b _ _
  unfold merged
  positivity
#print axioms guardCost
end
end Uniform2754.ChainScalarProof
