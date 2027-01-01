import ReaderMeasureSpace2752

/-! CM on the exterior including the realized suffix, ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Space
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option exponentiation.threshold 550

variable (s : Space) (n : ℕ)
abbrev Exterior := s.early.I × Tape n
def exterior (b : s.Leaf n) : s.Exterior n := (b.1.1,b.2.2)
def column (b : s.Leaf n) : Column := b.1.2.1
def marginal (e : s.Exterior n) : ℚ := s.early.wt e.1 / Fintype.card (Tape n)

theorem marginal_total : ∑ e, s.marginal n e = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl ?_) s.early.total
  intro a _
  simp only [marginal,sum_const,card_univ,nsmul_eq_mul]
  have h : (Fintype.card (Tape n) : ℚ) ≠ 0 := by positivity
  exact mul_div_cancel₀ _ h

theorem one_tape (i : s.Fine) (d : Tape n) :
    (∑ z : s.Pair n i, if z.2 = d then s.wt n ⟨i,z⟩ else 0) =
      s.price i / Fintype.card (Tape n) := by
  rw [Fintype.sum_prod_type]
  simp only [wt,Fintype.card_prod,Nat.cast_mul,ite_mul,sum_ite_eq',mem_univ,
    if_true,sum_const,card_univ,nsmul_eq_mul]
  have hw : (Fintype.card (Words (s.cells i)) : ℚ) ≠ 0 := by positivity
  rw [mul_comm (Fintype.card (Words (s.cells i)) : ℚ) (Fintype.card (Tape n) : ℚ),
    div_mul_eq_div_div,
    mul_div_cancel₀ _ hw]

theorem cm (e : s.Exterior n) (j : Column) :
    (∑ b : s.Leaf n, if s.exterior n b = e ∧ s.column n b = j then s.wt n b else 0) =
      s.marginal n e / 2^256 := by
  rcases e with ⟨a,d⟩
  rw [Fintype.sum_sigma]
  have inner (i : s.Fine) :
      (∑ z : s.Pair n i, if s.exterior n ⟨i,z⟩ = (a,d) ∧ s.column n ⟨i,z⟩ = j
        then s.wt n ⟨i,z⟩ else 0) =
      if i.1 = a then (if i.2.1 = j then s.price i / Fintype.card (Tape n) else 0)
        else 0 := by
    by_cases ha : i.1 = a
    · by_cases hj : i.2.1 = j
      · simpa only [exterior,column,Prod.mk.injEq,ha,hj,true_and,and_true,if_true]
          using s.one_tape n i d
      · simp [exterior,column,hj,ha]
    · simp [exterior,column,ha]
  simp_rw [inner]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single a]
  · simp only [if_pos (show a = a from rfl),Fintype.sum_sigma]
    rw [sum_eq_single j]
    · simp only [if_pos (show j = j from rfl),price,← sum_div,← mul_sum,Draw.total,mul_one,marginal,columns,
        Nat.cast_pow,Nat.cast_ofNat]
      exact div_right_comm _ _ _
    · intro k _ ne
      simp [ne]
    · simp
  · intro b _ ne
    simp [ne]
  · simp

#print axioms marginal_total
#print axioms one_tape
#print axioms cm
end
end Uniform2752.Reader.Prep.Measure.Space
