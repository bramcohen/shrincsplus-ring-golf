import Uniform2754HighSourceOrderedEventOrdDateSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
open Finset
local notation "C" => ZMod 2049

/-- A short single run with a child on the far arc: every child's predecessor is a
start of `K ∪ pair x` and sits at an offset in `[118, 1929]` from `x`, hence in any
mask covering the offsets `[95, 1954]`.  There are at least two children. -/
theorem short_count {mask : Finset C} {x : C} (ha : ∀ i : ℕ, 95 ≤ i → i ≤ 1954 → x + ↑i ∈ mask)
    {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hr : l.length = 1)
    (hn : l.sum < 450) (hh : ∃ c ∈ (kids S).image cc, Far x c) (hne : S.Nonempty) :
    let K := (kids S).image cc
    Disjoint K (pair x) ∧ 2 ≤ (Dense.starts (K ∪ pair x) ∩ mask).card := by
  intro K
  have hdis : Disjoint K (pair x) := (short_starts hl hr (by omega) hh hne).1
  refine ⟨hdis, ?_⟩
  have h := away hl hr (by omega) hh
  obtain ⟨a, hrun⟩ := short_run hl hr
  obtain ⟨c, hc, i, hi, hi', he⟩ := hh
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
  obtain ⟨j, hj, ej⟩ := chain_kids_interval hrun v hv
  have hs : K.image (fun y => y - 1) ⊆ Dense.starts (K ∪ pair x) ∩ mask := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    obtain ⟨k, hk, ek⟩ := chain_kids_interval hrun w hw
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro hp
      rcases mem_union.mp hp with hpk | hpr
      · obtain ⟨u, hu, eu⟩ := mem_image.mp hpk
        have e : sh u = w := cc_inj (by rw [cc_sh, eu, sub_add_cancel])
        exact chain_kids_no_pair hrun (by omega) hu (e.symm ▸ hw)
      · simp only [pair, mem_insert, mem_singleton] at hpr
        rcases hpr with he' | he'
        · exact h _ hy 2 (by omega) (by push_cast; linear_combination he')
        · exact h _ hy 4 (by omega) (by push_cast; linear_combination he')
    · rw [sub_add_cancel]
      exact mem_union_left _ hy
    · have hm := ha (i + 2 * k - (2 * j + 1)) (by omega) (by omega)
      have e : cc w - 1 = x + ((i + 2 * k - (2 * j + 1) : ℕ) : C) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linear_combination ek + he - ej
      rw [e]
      exact hm
  have hcard := card_le_card hs
  rw [card_image_of_injective _ (fun a b hab => sub_left_inj.mp hab)] at hcard
  have hk : 2 ≤ K.card := by unfold K; rw [card_image_cc]; exact two_le_kids_card hne
  omega

#print axioms short_count
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
