import Uniform2754HighSourceOrderedCoarse
/-!
Layer cake for stochastic domination (amine-s1), step C2-generic of the coupling.  DRAFT, UNTESTED (not built).  No `sorry`.

`Dominates μ ν` (up-set masses) gives `∑ μ g ≤ ∑ ν g` for every nonnegative monotone `g` on a finite preorder: `g` is peeled into its minimum, the
indicator of the up-set `{g > min}` times the gap to the second value, and a remainder with one value fewer (induction on the number of values of `g`).
This is the functional form the sequential (Markov) coupling needs: the value of the future is a monotone function of the past.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

theorem dominates_sum_mono_aux {α : Type} [Fintype α] [Preorder α] {μ ν : α → ℚ}
    (h : Dominates μ ν) :
    ∀ n : ℕ, ∀ g : α → ℚ, (Finset.univ.image g).card ≤ n → (∀ x, 0 ≤ g x) →
      (∀ x y, x ≤ y → g x ≤ g y) → ∑ x, μ x * g x ≤ ∑ x, ν x * g x := by
  classical
  intro n
  induction n with
  | zero =>
    intro g hc _ _
    have hE : (Finset.univ : Finset α) = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hp : (Finset.univ.image g).Nonempty := ⟨g x, Finset.mem_image_of_mem g hx⟩
      have := Finset.card_pos.mpr hp
      omega
    simp [hE]
  | succ n ih =>
    intro g hc g0 gm
    by_cases hα : (Finset.univ : Finset α).Nonempty
    · have himg : (Finset.univ.image g).Nonempty := hα.image g
      obtain ⟨m, hm⟩ : ∃ m, m = (Finset.univ.image g).min' himg := ⟨_, rfl⟩
      have hmle : ∀ x, m ≤ g x := fun x => by
        rw [hm]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem g (Finset.mem_univ x))
      have hmmem : m ∈ Finset.univ.image g := by rw [hm]; exact Finset.min'_mem _ _
      have hm0 : 0 ≤ m := by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmmem
        rw [← hx]; exact g0 x
      have h1 : ∑ x, μ x ≤ ∑ x, ν x := h Finset.univ (fun _ _ y _ => Finset.mem_univ y)
      obtain ⟨U, hU⟩ : ∃ U : Finset α, U = Finset.univ.filter fun x => m < g x := ⟨_, rfl⟩
      have hUmem : ∀ x, x ∈ U ↔ m < g x := fun x => by simp [hU]
      have hUup : ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U := by
        intro x hx y hxy
        rw [hUmem] at hx ⊢
        exact lt_of_lt_of_le hx (gm x y hxy)
      by_cases hUe : U.Nonempty
      · have hUi : (U.image g).Nonempty := hUe.image g
        obtain ⟨m', hm'⟩ : ∃ m', m' = (U.image g).min' hUi := ⟨_, rfl⟩
        have hm'U : ∃ x0 ∈ U, g x0 = m' := by
          have := Finset.min'_mem _ hUi
          rw [← hm'] at this
          obtain ⟨x0, hx0, e⟩ := Finset.mem_image.mp this
          exact ⟨x0, hx0, e⟩
        have hm'le : ∀ x ∈ U, m' ≤ g x := fun x hx => by
          rw [hm']; exact Finset.min'_le _ _ (Finset.mem_image_of_mem g hx)
        have hmm' : m < m' := by
          obtain ⟨x0, hx0, e⟩ := hm'U
          rw [← e]; exact (hUmem x0).mp hx0
        obtain ⟨g3, hg3⟩ : ∃ g3 : α → ℚ, ∀ x, g3 x = if m < g x then g x - m' else 0 := ⟨_, fun _ => rfl⟩
        have hg : ∀ x, g x = m + (m' - m) * (if x ∈ U then 1 else 0) + g3 x := by
          intro x
          by_cases hx : m < g x
          · have hxU : x ∈ U := (hUmem x).mpr hx
            rw [hg3, if_pos hx, if_pos hxU]; ring
          · have hxU : x ∉ U := fun hh => hx ((hUmem x).mp hh)
            have hgx : g x = m := le_antisymm (not_lt.mp hx) (hmle x)
            rw [hg3, if_neg hx, if_neg hxU, hgx]; ring
        have e3 : ∀ f : α → ℚ, ∑ x, f x * g x =
            m * ∑ x, f x + (m' - m) * ∑ x ∈ U, f x + ∑ x, f x * g3 x := by
          intro f
          calc ∑ x, f x * g x
              = ∑ x, (m * f x + (m' - m) * (f x * (if x ∈ U then 1 else 0)) + f x * g3 x) :=
                Finset.sum_congr rfl fun x _ => by rw [hg x]; ring
            _ = m * ∑ x, f x + (m' - m) * ∑ x, f x * (if x ∈ U then 1 else 0) + ∑ x, f x * g3 x := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = _ := by rw [← sum_up U f]
        have h2 : ∑ x ∈ U, μ x ≤ ∑ x ∈ U, ν x := h U hUup
        have g30 : ∀ x, 0 ≤ g3 x := by
          intro x
          rw [hg3]
          by_cases hx : m < g x
          · rw [if_pos hx]; linarith [hm'le x ((hUmem x).mpr hx)]
          · rw [if_neg hx]
        have g3m : ∀ x y, x ≤ y → g3 x ≤ g3 y := by
          intro x y hxy
          rw [hg3 x, hg3 y]
          by_cases hx : m < g x
          · have hy : m < g y := lt_of_lt_of_le hx (gm x y hxy)
            rw [if_pos hx, if_pos hy]; linarith [gm x y hxy]
          · rw [if_neg hx]
            by_cases hy : m < g y
            · rw [if_pos hy]; linarith [hm'le y ((hUmem y).mpr hy)]
            · rw [if_neg hy]
        have hcard : (Finset.univ.image g3).card ≤ n := by
          have hsub : Finset.univ.image g3 ⊆ ((Finset.univ.image g).erase m).image (fun v => v - m') := by
            intro v hv
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
            rw [Finset.mem_image]
            by_cases hx : m < g x
            · refine ⟨g x, Finset.mem_erase.mpr ⟨ne_of_gt hx, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩, ?_⟩
              rw [hg3, if_pos hx]
            · obtain ⟨x0, _, e⟩ := hm'U
              refine ⟨m', Finset.mem_erase.mpr ⟨ne_of_gt hmm', ?_⟩, ?_⟩
              · rw [← e]; exact Finset.mem_image_of_mem g (Finset.mem_univ x0)
              · rw [hg3, if_neg hx]; ring
          calc (Finset.univ.image g3).card
              ≤ (((Finset.univ.image g).erase m).image (fun v => v - m')).card := Finset.card_le_card hsub
            _ ≤ ((Finset.univ.image g).erase m).card := Finset.card_image_le
            _ = (Finset.univ.image g).card - 1 := Finset.card_erase_of_mem hmmem
            _ ≤ n := by omega
        have h3 := ih g3 hcard g30 g3m
        rw [e3 μ, e3 ν]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hm0)
          (mul_le_mul_of_nonneg_left h2 (le_of_lt (sub_pos.mpr hmm')))) h3
      · have hgm : ∀ x, g x = m := fun x =>
          le_antisymm (not_lt.mp fun hh => hUe ⟨x, (hUmem x).mpr hh⟩) (hmle x)
        simp_rw [hgm, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right h1 hm0
    · have hE : (Finset.univ : Finset α) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hα
      simp [hE]

/-- **Layer cake.**  Stochastic domination integrates every nonnegative monotone function. -/
theorem dominates_sum_mono {α : Type} [Fintype α] [Preorder α] {μ ν : α → ℚ} (h : Dominates μ ν)
    (g : α → ℚ) (g0 : ∀ x, 0 ≤ g x) (gm : ∀ x y, x ≤ y → g x ≤ g y) :
    ∑ x, μ x * g x ≤ ∑ x, ν x * g x :=
  dominates_sum_mono_aux h _ g le_rfl g0 gm

#print axioms dominates_sum_mono
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
