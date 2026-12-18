import RootCountMass
namespace Short2755.Primary.RootGame.CountCert
open Windows Distinct Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

theorem pascal (n : ℕ) (p : ℚ) (j : ℕ) :
    prob (n+1) p (j+1) = (1-p)*prob n p (j+1) + p*prob n p j := by
  unfold prob
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ, pow_succ]
  by_cases h : n < j+1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    ring
  · rw [show n-j = n-(j+1)+1 by omega, pow_succ]
    ring

theorem exactSingle (p : ℚ) (f : ℕ → ℚ) (hf : Good f) (n i : ℕ) :
    single p f n i = ∑ j ∈ range 29, prob n p j * f (i+j) := by
  induction n generalizing i with
  | zero =>
    rw [single, sum_range_succ']
    simp [prob, Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  | succ n ih =>
    rw [single, ih, ih]
    have a : prob (n+1) p 0 = (1-p)*prob n p 0 := by
      simp [prob,pow_succ,mul_comm]
    rw [sum_range_succ' (fun j => prob (n+1) p j * f (i+j)),a]
    rw [sum_range_succ' (fun j => prob n p j * f (i+j))]
    rw [sum_range_succ (fun j => prob n p j * f (i+1+j)),hf.cut (i+1+28) (by omega)]
    simp only [mul_zero,add_zero, mul_add, mul_sum]
    rw [add_right_comm, ←sum_add_distrib, mul_assoc (1-p) (prob n p 0)]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pascal, show i+1+j = i+(j+1) by omega]
    ring

theorem singleBound (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z)
    (f : ℕ → ℚ) (hf : Good f) (h0 : f 0 = 0) :
    single (rate V k) f (2^40+r.cap) 0 ≤
      ∑ i ∈ range 28, mass r k (i+1) * f (i+1) := by
  rw [exactSingle _ _ hf, sum_range_succ']
  simp only [Nat.zero_add, h0, mul_zero, add_zero]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (massBound r hr k _ (by have := mem_range.mp hi; omega)
    hl hu) (hf.nn _)

#print axioms singleBound
end
end Short2755.Primary.RootGame.CountCert
