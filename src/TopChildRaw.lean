import TopChildGrid
import Uniform2752Residues

/-! HT3 positions 8 through 15 use a modulus that does not divide
the 120-bit draw range. Pay for this in the grid's initial value,
without adding a whole block to the exponent at every position. -/

namespace Uniform2752.Top.Child
open RootRead Reuse Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false
noncomputable section

private theorem correction :
    (((2^120/56+1 : ℕ) : ℝ) * 56 / 2^120) ^ 526 ≤ margin := by
  unfold margin
  rw [div_pow, div_le_div_iff₀ (by positivity) positive]
  exact_mod_cast (by decide +kernel :
    ((2^120/56+1) * 56)^526 * scale ≤ (scale+1) * (2^120)^526)

/-- In the order left list, right list. -/
def halves (m : ℕ) : (Fin 526 → Fin m) ≃ Tape 263 (Fin m) :=
  (finSumFinEquiv (m := 263) (n := 263)).symm.arrowCongr (Equiv.refl _)

/-- Use the same price as for uniform labels on all demands, even
though some residues have one more preimage than others. -/
theorem raw56 (t : ℕ) :
    (𝔼 h : Fin 526 → Fin (2^120),
      z ^ (2 * reach (halves 56 (residue (by decide) ∘ h)) t)) ≤ z^(235+t) := by
  by_cases ht : 0 < t
  · let F (r : Tape 263 (Fin 56)) := z ^ (2 * reach r t)
    have h := Residues.listBound _ _ (Clash.buckets (2^120) 56 (by decide)) 526
      (fun r => F (halves 56 r)) (fun _ => pow_nonneg (zero_le_one.trans RootRead.one_le) _)
    rw [ex_equiv (halves 56) F, Fintype.card_fin, Fintype.card_fin] at h
    refine h.trans (le_trans ?_ (row56.reserve (by decide) ht))
    apply mul_le_mul_of_nonneg_right _ (expect_nonneg fun _ _ =>
      pow_nonneg (zero_le_one.trans RootRead.one_le) _)
    simpa only [Nat.cast_ofNat, Nat.cast_pow] using correction
  · have : t = 0 := by omega
    subst t
    simp [reach, tauH]
    exact one_le_pow₀ RootRead.one_le

#print axioms raw56
end
end Uniform2752.Top.Child
