import Uniform2752RetainedLocal

/-! RetainedContact2752 §4. Sum over the eligible labels of one
nonhead. Subtract exit excesses on the actual exit labels only.
The basic price loses one unit per excluded label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
open Finset Contacts Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {L : Type} [Fintype L]

structure Eligible (L : Type) [Fintype L] (u e s z D : ℕ) (guard : Bool) (weight : L → ℚ) where
  pool : Finset L
  exits : Finset L
  subset : exits ⊆ pool
  distinct : pool.card + D ≤ Fintype.card L
  zero : ∀ l ∉ pool, weight l = 0
  turn : L → ℕ
  start : L → ℕ
  active : ∀ l ∈ exits, activeExit s (turn l) guard
  limit : ∀ b ≤ 8, (∀ l ∈ exits, turn l / 4 = b) →
    exits.card ≤ e + if u = 16 ∧ b = 0 then 2 else 0
  last : ∀ l ∈ exits, weight l * 2048 ≤ Fresh.released (start l) (s-(turn l+1)) z
  other : ∀ l ∈ pool, l ∉ exits →
    (∃ w < u, weight l * 2048 ≤ fresh u w s z) ∨
    (∃ a d, weight l * 2048 ≤ Fresh.released a d z - delta a d z)

variable {u e s z D : ℕ} {g : Bool} {weight : L → ℚ}

def nonhead (u q e s D : ℕ) (g : Bool) :=
  (basicPrice u q s - D + exitPrice u e s g) / 2048

theorem Eligible.bound (h : Eligible L u e s z D g weight)
    (pos : 0 < Fintype.card L) (hz : z < 2049) (hs : s ≤ 45) (hg : g = true → s = 44) :
    ∑ l, weight l ≤ nonhead u (Fintype.card L) e s D g := by
  let extra := fun l => if l ∈ h.exits then delta (h.start l) (s-(h.turn l+1)) z else 0
  have core : ∀ l ∈ h.pool, weight l * 2048 - extra l ≤
      basicPrice u (Fintype.card L) s / Fintype.card L := by
    intro l hl
    dsimp only [extra]
    by_cases hx : l ∈ h.exits
    · rw [if_pos hx]
      exact (sub_le_sub (h.last l hx) le_rfl).trans (release_basic _ _ _ _ _ _ pos)
    rw [if_neg hx,sub_zero]
    rcases h.other l hl hx with ⟨w,hw,hf⟩ | ⟨a,d,hr⟩
    · exact hf.trans (fresh_le hw hz pos s)
    exact hr.trans (release_basic a d z _ u s pos)
  have base := basic_sum h.pool (fun l => weight l * 2048 - extra l) D
    (basicPrice u (Fintype.card L) s) (by exact_mod_cast pos) (le_max_left _ _) h.distinct core
  have exits : ∑ l ∈ h.pool, extra l ≤ (exitPrice u e s g : ℚ) := by
    dsimp only [extra]
    rw [← sum_filter,show h.pool.filter (· ∈ h.exits) = h.exits by
      ext l
      rw [mem_filter]
      exact and_iff_right_of_imp fun hl => h.subset hl]
    exact exit_sum hs hg h.exits h.turn h.start h.active h.limit
  have eq : ∑ l ∈ h.pool, weight l = ∑ l, weight l :=
    sum_subset (subset_univ _) fun l _ hl => h.zero l hl
  rw [sum_sub_distrib,← sum_mul,eq] at base
  rw [nonhead,le_div_iff₀ (by norm_num)]
  exact (sub_le_iff_le_add.mp base).trans (add_le_add le_rfl exits)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
