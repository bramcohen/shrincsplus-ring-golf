import Uniform2752InteriorBandDirectSet

/-! All lifted intervals at offset eleven fit in one period. The
private-cell test allows two contributors and at most one older one. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

theorem bounds : ∀ x ∈ donors, -512 ≤ left 11 x ∧ right 11 x ≤ 1536 := by
  decide +kernel

theorem sep : ∀ x ∈ donors, ∀ y ∈ donors, hi x ≤ lo y → right 11 x ≤ left 11 y := by
  decide +kernel

theorem older : ∀ x ∈ donors, ∀ y ∈ donors, 2 ≤ x.1.val → 2 ≤ y.1.val →
    lo x < lo y → hi x < hi y → hi x ≤ lo y := by
  decide +kernel

variable {S : Finset Arc} {r : ℤ} {x y : Arc}

theorem overlap (sx : x ∈ donors) (sy : y ∈ donors) (a : Hit 11 r x) (b : Hit 11 r y) :
    lo y < hi x := by
  obtain ⟨_,u,l,h,e⟩ := a
  obtain ⟨_,v,l',h',e'⟩ := b
  obtain ⟨a,b⟩ := bounds x sx
  obtain ⟨c,d⟩ := bounds y sy
  by_contra! bad
  have := sep x sx y sy bad
  unfold same at e e'
  omega

theorem at_most_two (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 11 r x) :
    S.card ≤ 2 := by
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha,first⟩ := S.exists_min_image lo ne
    obtain ⟨b,hb,last⟩ := S.exists_max_image lo ne
    have inc : S ⊆ {a,b} := by
      intro x hx
      by_cases ax : a = x
      · simp [ax]
      by_cases xb : x = b
      · simp [xb]
      have l := (h.strict ha hx ax (first x hx)).1
      have r' := (h.strict hx hb xb (last x hx)).1
      exact False.elim (lt_asymm (h.skip ha hx hb l r')
        (overlap (sub ha) (sub hb) (hit a ha) (hit b hb)))
    exact (card_le_card inc).trans (by simpa using card_insert_le a {b})
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem one_old (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 11 r x) :
    (S.filter fun x => 2 ≤ x.1.val).card ≤ 1 := by
  have bad (x y : Arc) (hx : x ∈ S) (hy : y ∈ S) (a : 2 ≤ x.1.val) (b : 2 ≤ y.1.val)
      (ne : x ≠ y) (le : lo x ≤ lo y) : False := by
    obtain ⟨l,u⟩ := h.strict hx hy ne le
    exact (not_le.mpr (overlap (sub hx) (sub hy) (hit x hx) (hit y hy)))
      (older x (sub hx) y (sub hy) a b l u)
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,a⟩ := mem_filter.mp hx
  obtain ⟨hy,b⟩ := mem_filter.mp hy
  by_contra ne
  exact (le_total (lo x) (lo y)).elim (bad x y hx hy a b ne) (bad y x hy hx b a (Ne.symm ne))

#print axioms at_most_two
#print axioms one_old
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
