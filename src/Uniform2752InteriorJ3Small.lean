import Uniform2752InteriorBandSieveUpperRef
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! InteriorLoadBound2752 section 2: the `while` loop of `small` in closed form.
`smallLoop_eq`: the loop stops at the first stage that passes `Stop`, with the
products of the successful steps. `stop_iff`: below `K` a stage stops exactly
when the rate reaches the threshold `U j`. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Finset

/-- The numerator factor of step `j`. -/
def xs (r m g j : Nat) : Nat := (r - m - j) * 3 * (4 * g)

/-- The denominator factor of step `j`. -/
def ys (c : Int) (j : Nat) : Nat := B * (c - 8 * j).toNat

/-- Stage `j` of the loop returns. -/
def Stop (q r m g : Nat) (c : Int) (d j : Nat) : Prop :=
  ¬ ((8 * j : Int) < c ∧ m + j < q) ∨ ys c j * d ≤ xs r m g j * max d ((j + 1) * 1024)

theorem smallLoop_eq (q r m g : Nat) (c : Int) (d : Nat) (k' : Nat) :
    ∀ f k num den, k ≤ k' → k' ≤ k + f → Stop q r m g c d k' →
      (∀ j, k ≤ j → j < k' → ¬ Stop q r m g c d j) →
      smallLoop q r m g c d f k num den =
        (k', d, num * ∏ j ∈ Ico k k', xs r m g j, den * ∏ j ∈ Ico k k', ys c j) := by
  intro f
  induction f with
  | zero =>
    intro k num den h1 h2 _ _
    have : k = k' := by omega
    subst this
    simp [smallLoop]
  | succ f ih =>
    intro k num den h1 h2 hs hn
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · subst e
      simp only [Ico_self, prod_empty, mul_one]
      unfold smallLoop
      unfold Stop at hs
      by_cases a : (8 * k : Int) < c ∧ m + k < q
      · rw [if_pos a]
        have hy : ys c k * d ≤ xs r m g k * max d ((k + 1) * 1024) := hs.resolve_left (not_not.mpr a)
        simp only [xs, ys] at hy
        rw [if_pos hy]
      · rw [if_neg a]
    · have ns := hn k le_rfl lt
      unfold Stop at ns
      push Not at ns
      obtain ⟨a, hy⟩ := ns
      unfold smallLoop
      rw [if_pos a]
      simp only [xs, ys] at hy
      rw [if_neg (by omega)]
      rw [ih (k + 1) _ _ lt (by omega) hs (fun j hj hj' => hn j (by omega) hj'),
        prod_eq_prod_Ico_succ_bot lt, prod_eq_prod_Ico_succ_bot lt]
      simp only [xs, ys, mul_assoc]

/-- The number of stages that may continue. -/
def KOf (q m : Nat) (c : Int) : Nat := min (if 0 < c then (c.toNat + 7) / 8 else 0) (q - m)

theorem lt_K_iff (q m : Nat) (c : Int) (j : Nat) :
    j < KOf q m c ↔ ((8 * j : Int) < c ∧ m + j < q) := by
  unfold KOf
  by_cases hc : 0 < c
  · rw [if_pos hc]
    have : (8 * j : Int) < c ↔ j < (c.toNat + 7) / 8 := by omega
    rw [this]; omega
  · rw [if_neg hc]; omega

/-- The threshold of stage `j < K`; 61 stands for infinity. -/
def U (m g d : Nat) (c : Int) (j : Nat) : Nat :=
  if g = 0 then 61 else
  m + j + (B * (c - 8 * j).toNat * d + (12 * g * max d (1024 * (j + 1))) - 1) /
    (12 * g * max d (1024 * (j + 1)))

theorem stop_iff (q r m g : Nat) (c : Int) (d j : Nat) (hd : 0 < d) (hr : r < 61)
    (hj : j < KOf q m c) : Stop q r m g c d j ↔ U m g d c j ≤ r := by
  have hj' := (lt_K_iff q m c j).mp hj
  have hp : 0 < (c - 8 * j).toNat := by omega
  have hS : Stop q r m g c d j ↔ ys c j * d ≤ xs r m g j * max d ((j + 1) * 1024) := by
    unfold Stop; constructor
    · rintro (h | h)
      · exact absurd hj' h
      · exact h
    · exact Or.inr
  rw [hS]
  unfold U xs ys
  have hN : 0 < B * (c - 8 * j).toNat * d := Nat.mul_pos (Nat.mul_pos (by simp [B]) hp) hd
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl]
    simp only [Nat.mul_zero, zero_mul]
    omega
  · rw [if_neg hg]
    rw [show (j + 1) * 1024 = 1024 * (j + 1) by ring]
    set M := max d (1024 * (j + 1))
    set N := B * (c - 8 * j).toNat * d
    have hM : 0 < 12 * g * M :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hg)) (lt_max_of_lt_left hd)
    have key : N ≤ (r - m - j) * 3 * (4 * g) * M ↔ N ≤ (r - m - j) * (12 * g * M) := by
      rw [show (r - m - j) * 3 * (4 * g) * M = (r - m - j) * (12 * g * M) by ring]
    rw [key]
    have cd : (N + 12 * g * M - 1) / (12 * g * M) ≤ r - m - j ↔ N ≤ (r - m - j) * (12 * g * M) := by
      rw [Nat.div_le_iff_le_mul_add_pred hM, mul_comm (r - m - j)]
      generalize 12 * g * M * (r - m - j) = P
      omega
    have pos : 0 < (N + 12 * g * M - 1) / (12 * g * M) := Nat.div_pos (by omega) hM
    rw [← cd]
    omega

theorem falling_add (r m : Nat) : ∀ k, falling r (m + k) = falling r m * ∏ j ∈ range k, (r - m - j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, falling, ih, prod_range_succ, Nat.sub_sub, mul_assoc]

theorem num_eq (r m g k : Nat) :
    falling r m * ∏ j ∈ Ico 0 k, xs r m g j = falling r (m + k) * (12 * g) ^ k := by
  rw [falling_add, ← range_eq_Ico]
  simp only [xs, prod_mul_distrib, prod_const, card_range]
  rw [show 12 * g = g * 3 * 4 by ring, mul_pow, mul_pow]
  ring

theorem den_eq (m k : Nat) (c : Int) :
    B ^ m * ∏ j ∈ Ico 0 k, ys c j = B ^ (m + k) * ∏ j ∈ range k, (c - 8 * j).toNat := by
  rw [← range_eq_Ico]
  simp only [ys, prod_mul_distrib, prod_const, card_range]
  ring

/-- The closed form of `small` at a feasible profile, from the stage `k` the
rate selects: every earlier threshold above the rate, and `U k` at most the
rate unless `k = K`. -/
theorem small_eq (q r m g : Nat) (c : Int) (k : Nat) (hr : r < 61)
    (feas : ¬ (q < m ∨ (8 * (q - m) : Int) < c)) (hk : k ≤ KOf q m c)
    (hlo : k < KOf q m c → U m g (max 1 (4 * g * T)) c k ≤ r)
    (hhi : ∀ j < k, r < U m g (max 1 (4 * g * T)) c j) :
    small q r m c g = some (k, max 1 (4 * g * T), falling r (m + k) * (12 * g) ^ k,
      B ^ (m + k) * ∏ j ∈ range k, (c - 8 * j).toNat) := by
  unfold small
  rw [if_neg feas]
  dsimp only
  have hd : 0 < max 1 (4 * g * T) := lt_max_of_lt_left Nat.one_pos
  have hK : KOf q m c ≤ q := by unfold KOf; omega
  rw [smallLoop_eq q r m g c _ k q 0 _ _ (Nat.zero_le _) (by omega)]
  · rw [num_eq, den_eq]
  · rcases Nat.eq_or_lt_of_le hk with e | lt
    · left
      intro h
      have := (lt_K_iff q m c k).mpr h
      omega
    · exact (stop_iff q r m g c _ k hd hr lt).mpr (hlo lt)
  · intro j _ hj h
    have hjK : j < KOf q m c := by omega
    have := (stop_iff q r m g c _ j hd hr hjK).mp h
    have := hhi j hj
    omega

end Uniform2752InteriorJ3
