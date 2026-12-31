import RootEarlyFM
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ} {n : I → ℕ}
def HasMoments (μ : Law I) (q : ℕ) (n : I → ℕ) : Prop :=
 ∀ j, μ.ev (fun i => ((n i).choose j : ℚ)) ≤ (q.choose j : ℚ)*s^j
theorem HasMoments.support (h : HasMoments μ q n) (i : I) (hi : μ.wt i ≠ 0) : n i ≤ q := by
 by_contra! hu
 have z := h (q+1)
 rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),Nat.cast_zero,zero_mul] at z
 have hz : 0 < μ.wt i * ((n i).choose (q+1) : ℚ) :=
  mul_pos (lt_of_le_of_ne (μ.pos i) (Ne.symm hi)) (by exact_mod_cast Nat.choose_pos hu)
 exact (not_lt.mpr z) (hz.trans_le (single_le_sum
  (f:=fun k => μ.wt k * ((n k).choose (q+1) : ℚ))
  (fun k _ => mul_nonneg (μ.pos _) (Nat.cast_nonneg _)) (mem_univ i)))
end
end Short2755.Primary.RootGame
