import Uniform2752InteriorJ3Small

/-! InteriorLoadBound2752 section 3: `levels` in closed form. Level `l` of a
tail `(k, d, num, den)` is `ceildiv (num * pa l * SCALE) (den * qb l)` with the
products `pa`, `qb` of the first `l` level ratios; below `CUT` the levels
`h - i ≤ k` appear in place, and at `CUT` the first terminal level that
`lSearch` finds. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Finset

def pa (i k l : Nat) : Nat := ∏ j ∈ range l, (i + j + 1) * (k - j) * 1024
def qb (d l : Nat) : Nat := ∏ j ∈ range l, (j + 1) * d

/-- Level `l` of a tail. -/
def lv (i k d num den l : Nat) : Nat := ceildiv (num * pa i k l * SCALE) (den * qb d l)

/-- The first terminal level from `l`, with fuel. -/
def lSearch (i k d : Nat) : Nat → Nat → Nat
  | 0, l => l
  | f + 1, l =>
    if l < k ∧ ¬ ((i + l + 1) * (k - l) * 1024 ≤ (l + 1) * d) then lSearch i k d f (l + 1) else l

/-- The value at row `h` of `levels i (k, d, num, den)`. -/
def atRow (i k d num den h : Nat) : Nat :=
  if h < CUT then (if i ≤ h ∧ h - i ≤ k then lv i k d num den (h - i) else 0)
  else if i + k < CUT then 0 else lv i k d num den (lSearch i k d k (CUT - i))

theorem pa_succ (i k l : Nat) : pa i k (l + 1) = pa i k l * ((i + l + 1) * (k - l) * 1024) := by
  simp [pa, prod_range_succ]

theorem qb_succ (d l : Nat) : qb d (l + 1) = qb d l * ((l + 1) * d) := by
  simp [qb, prod_range_succ]

theorem levelsTop_eq (i k d num den : Nat) : ∀ f l,
    levelsTop i k d f l (num * pa i k l) (den * qb d l) = lv i k d num den (lSearch i k d f l) := by
  intro f
  induction f with
  | zero => intro l; rfl
  | succ f ih =>
    intro l
    unfold levelsTop lSearch
    by_cases hl : l < k
    · by_cases hp : (i + l + 1) * (k - l) * 1024 ≤ (l + 1) * d
      · simp only [hl, hp, if_true, not_true, and_false, if_false]; rfl
      · simp only [hl, hp, if_true, if_false, not_false_eq_true, and_self]
        rw [← ih (l + 1), pa_succ, qb_succ]
        simp only [mul_assoc]
    · simp only [hl, if_false, false_and]; rfl

theorem levelsLow_eq (i k d num den : Nat) (hi : i < CUT) : ∀ n f l, n ≤ f → l ≤ k → i + l + n = CUT →
    levelsLow i k d f l (num * pa i k l) (den * qb d l) =
      (List.range (n + 1)).map fun jj => atRow i k d num den (i + l + jj) := by
  intro n
  induction n with
  | zero =>
    intro f l _ hl e
    have top : levelsLow i k d f l (num * pa i k l) (den * qb d l) =
        [levelsTop i k d k l (num * pa i k l) (den * qb d l)] := by
      cases f with
      | zero => rfl
      | succ f => unfold levelsLow; rw [if_neg (by omega)]
    rw [top]
    show _ = [atRow i k d num den (i + l + 0)]
    unfold atRow
    rw [if_neg (by omega), if_neg (by omega), levelsTop_eq, show CUT - i = l by omega]
  | succ n ih =>
    intro f l hf hl e
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold levelsLow
    rw [if_pos (by omega)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have h0 : atRow i k d num den (i + l + 0) = ceildiv (num * pa i k l * SCALE) (den * qb d l) := by
      unfold atRow
      rw [if_pos (by omega), if_pos (by omega)]
      simp [lv]
    rw [h0]
    by_cases hk : k < l + 1
    · rw [if_pos hk]
      congr 1
      rw [show CUT - i - l = n + 1 by omega]
      symm
      refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
      intro b hb
      simp only [List.mem_map, List.mem_range, Function.comp] at hb
      obtain ⟨jj, _, rfl⟩ := hb
      unfold atRow
      split_ifs <;> omega
    · rw [if_neg hk]
      congr 1
      rw [show num * pa i k l * ((i + l + 1) * (k + 1 - (l + 1)) * 1024) = num * pa i k (l + 1) by
          rw [pa_succ, show k + 1 - (l + 1) = k - l by omega, mul_assoc],
        show den * qb d l * ((l + 1) * d) = den * qb d (l + 1) by rw [qb_succ, mul_assoc]]
      rw [ih f (l + 1) (by omega) (by omega) (by omega)]
      apply List.map_congr_left
      intro jj _
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      omega

theorem levels_eq (i k d num den : Nat) :
    levels i (k, d, num, den) =
      (List.range (CUT + 1 - min i CUT)).map fun jj => atRow i k d num den (min i CUT + jj) := by
  unfold levels
  dsimp only
  by_cases hi : i < CUT
  · have := levelsLow_eq i k d num den hi (CUT - i) CUT 0 (by omega) (Nat.zero_le _) (by omega)
    simp only [pa, qb, range_zero, prod_empty, mul_one, Nat.add_zero] at this
    rw [this, min_eq_left hi.le, show CUT + 1 - i = CUT - i + 1 by omega]
  · rw [min_eq_right (by omega), show CUT + 1 - CUT = 1 by rfl]
    show levelsLow i k d (6 + 1) 0 num den = _
    unfold levelsLow
    rw [if_neg (by omega)]
    show _ = [atRow i k d num den (CUT + 0)]
    unfold atRow
    rw [if_neg (by omega), if_neg (by omega), show CUT - i = 0 by omega]
    have := levelsTop_eq i k d num den k 0
    simp only [pa, qb, range_zero, prod_empty, mul_one] at this
    rw [this]

end Uniform2752InteriorJ3
