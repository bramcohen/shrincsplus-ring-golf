import Uniform2754LateWeightedRates

/-! A smaller second draw is paid by the full slot budget. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


variable {s : State} {r : Row} {t d dist m n : ℕ}

def pt (r : Row) (d dist : ℕ) (a : Bool) : ℚ :=
  (point r.width d dist a : ℚ) / unit

theorem pt_nn (r : Row) (d dist : ℕ) (a : Bool) : 0 ≤ pt r d dist a := by
  unfold pt
  positivity

theorem pt_le (r : Row) (d dist : ℕ) :
    pt r d dist true ≤ pt r d dist false := by
  unfold pt
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (point_mono _ _ _ _)) (by positivity)

theorem total_formula (s : State) (r : Row) (t d dist n : ℕ) :
    (s.total r t true d dist n : ℚ) / unit =
      pt r d dist (decide (t < r.start)) * (min s.group n : ℕ) +
        pt r d dist true * (↑(n-min s.group n) : ℚ) := by
  unfold State.total pt
  simp only [Bool.true_and,Bool.not_true,Bool.false_or,decide_eq_true_eq]
  split
  next h =>
    rw [min_eq_right h,Nat.sub_self,Nat.cast_mul,Nat.cast_zero]
    ring
  next h =>
    rw [min_eq_left (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    ring

theorem total_grow (a : Bool) (le : m ≤ n) :
    (s.total r t a d dist m : ℚ) / unit ≤ (s.total r t a d dist n : ℚ) / unit := by
  cases a
  · apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [State.total,Bool.not_false,Bool.true_or,if_true]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ le)
  · rw [total_formula,total_formula]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (pt_nn _ _ _ _))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (pt_nn _ _ _ _))

#print axioms total_grow
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
