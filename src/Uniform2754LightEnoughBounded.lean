import Uniform2754LightSparseEnough

/-! UNTESTED. A weaker premise for the `enough` guard. `dot l` only sums `n <= l` and `t <= n`, and `feed` reads the samples at
`(l-n) i (g+t) F (G+h) (n-t)` with `h <= min t 1`, so only `l' <= l`, `g <= g' <= g + l` and `G <= G' <= G + 1` matter. `enough_of_zero_bounded`
asks `V l' i g' F G' m = 0` only on that box (any `m`), and `enough_sample_bounded` asks `aged W q a b l' i g' F G' = 0` only on it.
No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem accumulate_eq_zero_below (f : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = 0) :
    WarmCore.Token.accumulate f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show WarmCore.Token.accumulate f n + f n = 0
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem entries_zero_bounded (V : Samples) (l i g F G n t : Nat) (hn : n ≤ l) (ht : t ≤ n)
    (h : ∀ l' g' G' m, l' ≤ l → g ≤ g' → g' ≤ g + l → G ≤ G' → G' ≤ G + 1 → V l' i g' F G' m = 0) :
    WarmCore.Intake.entries V l i g F G n t = 0 := by
  unfold WarmCore.Intake.entries
  apply accumulate_eq_zero_below
  intro hh hhl
  unfold WarmCore.Intake.feed
  by_cases hc : 1 < G + hh
  · rw [if_pos hc]
  · rw [if_neg hc, h (l-n) (g+t) (G+hh) (n-t) (by omega) (by omega) (by omega) (by omega) (by omega), Nat.mul_zero]

theorem enough_of_zero_bounded (V : Samples) (A : Cube) (l i g F G : Nat)
    (h : ∀ l' g' G' m, l' ≤ l → g ≤ g' → g' ≤ g + l → G ≤ G' → G' ≤ G + 1 → V l' i g' F G' m = 0) :
    enough V A l i g F G = true := by
  have hd : WarmCore.Intake.dot l (WarmCore.Intake.entries V l i g F G) (A l) = 0 := by
    unfold WarmCore.Intake.dot
    apply accumulate_eq_zero_below
    intro n hn
    apply accumulate_eq_zero_below
    intro t ht
    rw [entries_zero_bounded V l i g F G n t (by omega) (by omega) h, Nat.zero_mul]
  have big : 2^500 ≤ large := by
    unfold large
    exact Nat.pow_le_pow_right (by decide) (by decide)
  unfold enough
  rw [hd]
  apply decide_eq_true
  rw [Nat.zero_add]
  exact big

theorem enough_sample_bounded (W : Occupancy) (q a b : Nat) (A : Cube) (l i g F G : Nat)
    (h : ∀ l' g' G', l' ≤ l → g ≤ g' → g' ≤ g + l → G ≤ G' → G' ≤ G + 1 → aged W q a b l' i g' F G' = 0) :
    enough (sample W q a b) A l i g F G = true := by
  apply enough_of_zero_bounded
  intro l' g' G' m hl hg0 hg hG0 hG
  simp only [sample, h l' g' G' hl hg0 hg hG0 hG]
  have p0 : Bits.part 1024 0 m = 0 := by simp [Bits.part]
  rw [p0, Nat.zero_add]
  generalize a^(q-(l'+i+g')) = d
  by_cases hd : d = 0
  · subst hd
    simp
  · exact Nat.div_eq_of_lt (by omega)

#print axioms enough_of_zero_bounded
#print axioms enough_sample_bounded
end WarmCore.Intake.Flow
