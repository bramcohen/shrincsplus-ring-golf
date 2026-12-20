import Uniform2754CarrierFifthLabels

/-! Only the triangular day-20 output is needed to discharge the
incoming bound. All other coefficients vanish by the census limits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset ShiftFiber _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 1600000

theorem impossible (T : Table) (i h lo hi t : ℕ) (miss : ¬(lo ≤ h ∧ t ≤ min h hi)) :
    (Fourth.output (Fourth.states i h lo hi) T).coeff t = 0 := by
  rw [Fourth.output_coeff]
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hc,hl,hlo,hhi⟩ := (Fourth.mem_states _ _ _ _ p).mp hp
  unfold Census.load at hl
  unfold Moments.demand at hlo hhi
  have z : uses p t = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun l hl' => ?_
    simp only [mem_range] at hj hl'
    exact if_neg (by omega)
  rw [Moments.uses_eq] at z
  rw [(mul_eq_zero.mp z).resolve_left (by exact_mod_cast (Nat.factorial_pos t).ne'),mul_zero]

variable {n : ℕ}

theorem incoming (l : Label n) (T : Table) (q : ℕ → ℕ → ℕ)
    (bound : ∀ h, l.lo ≤ h → l.part.i+h < n → ∀ t ≤ min h l.hi,
      (Fourth.output (Fourth.states l.part.i h l.lo l.hi) T).coeff t ≤ (q h t : ℚ) / 2^144)
    (align : ∀ h, l.lo ≤ h → l.part.i+h < n → ∀ t ≤ min h l.hi,
      q h t ≤ (l.part.P.coeff t).coeff h * 2^l.exponent) :
    l.segment.Incoming T := by
  intro h fit t _
  change (Fourth.output (Fourth.states l.part.i h l.lo l.hi) T).coeff t ≤
    ((l.part.P.coeff t).coeff h : ℚ) * (2^l.exponent / 2^144)
  by_cases ok : l.lo ≤ h ∧ t ≤ min h l.hi
  · refine le_trans (bound h ok.1 fit t ok.2) ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast align h ok.1 fit t ok.2
  · rw [impossible _ _ _ _ _ _ ok]
    positivity

#print axioms incoming
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
