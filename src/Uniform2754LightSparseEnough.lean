import Uniform2754ChainWarmProofTraceFlow

/-! UNTESTED. The guard `Flow.enough` on a vanishing slice. `entries V l i g F G` only reads `V` at the same `i` and `F`
(through `feed`, at shifted `l`, `g`, `G` and the packed index), so if the whole `(i, F)` slice of the samples is zero every
entry is zero, the dot product with any row is zero, and `enough` holds because `2^500 <= large`. `enough_of_zero` states this
for a general sample table `V`; `enough_sample` specializes it to `Flow.sample`, whose slice is zero when `aged` is zero on it
(then `Bits.part 1024 0 m = 0` and the rounded-up division by the age scale is `0`). No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem accumulate_eq_zero_of (f : Nat → Nat) (n : Nat) (h : ∀ j, f j = 0) :
    WarmCore.Token.accumulate f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show WarmCore.Token.accumulate f n + f n = 0
    rw [ih, h n]

theorem entries_zero (V : Samples) (l i g F G n t : Nat)
    (h : ∀ l' g' G' m, V l' i g' F G' m = 0) :
    WarmCore.Intake.entries V l i g F G n t = 0 := by
  unfold WarmCore.Intake.entries
  apply accumulate_eq_zero_of
  intro hh
  simp [WarmCore.Intake.feed, h]

theorem enough_of_zero (V : Samples) (A : Cube) (l i g F G : Nat)
    (h : ∀ l' g' G' m, V l' i g' F G' m = 0) : enough V A l i g F G = true := by
  have hd : WarmCore.Intake.dot l (WarmCore.Intake.entries V l i g F G) (A l) = 0 := by
    unfold WarmCore.Intake.dot
    apply accumulate_eq_zero_of
    intro n
    apply accumulate_eq_zero_of
    intro t
    rw [entries_zero V l i g F G n t h, Nat.zero_mul]
  have big : 2^500 ≤ large := by
    unfold large
    exact Nat.pow_le_pow_right (by decide) (by decide)
  unfold enough
  rw [hd]
  apply decide_eq_true
  rw [Nat.zero_add]
  exact big

theorem enough_sample (W : Occupancy) (q a b : Nat) (A : Cube) (l i g F G : Nat)
    (h : ∀ l' g' G', aged W q a b l' i g' F G' = 0) :
    enough (sample W q a b) A l i g F G = true := by
  apply enough_of_zero
  intro l' g' G' m
  simp only [sample, h l' g' G']
  have p0 : Bits.part 1024 0 m = 0 := by simp [Bits.part]
  rw [p0, Nat.zero_add]
  generalize a^(q-(l'+i+g')) = d
  by_cases hd : d = 0
  · subst hd
    simp
  · exact Nat.div_eq_of_lt (by omega)

#print axioms enough_of_zero
#print axioms enough_sample
end WarmCore.Intake.Flow
