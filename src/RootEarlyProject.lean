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

theorem HasMoments.clamp (h : HasMoments μ q n) (f : ℕ → I → ℚ) :
    μ.ev (fun i => f (min (n i) q) i) = μ.ev (fun i => f (n i) i) := by
  apply sum_congr rfl
  intro i _
  by_cases hi : μ.wt i = 0
  · simp [hi]
  simp only [min_eq_left (h.support i hi)]

def HasMoments.count (h : HasMoments μ q n) : FactorialCount μ q where
  n i := min (n i) q
  bounded _ := min_le_right _ _
  moments j := (h.clamp (fun k _ => (k.choose j : ℚ))).le.trans (h j)

theorem HasMoments.bound (h : HasMoments μ q n) {w : Row} (ok : OK .equal w)
    (z : I → ℚ) (hz : μ.ev (fun i => (z i)^2) ≤ w.second)
    (lo : w.lo ≤ q) (hi : q ≤ w.hi) :
    μ.ev (fun i => if w.cap < n i then 1 else 2*(n i : ℚ)*z i) ≤ q*early131 w := by
  rw [← h.clamp (fun k i => if w.cap < k then 1 else 2*(k : ℚ)*z i)]
  exact fmBound h.count ok z hz lo hi

#print axioms HasMoments.bound
end
end Short2755.Primary.RootGame
