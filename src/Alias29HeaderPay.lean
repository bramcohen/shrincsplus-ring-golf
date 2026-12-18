import Alias29HeaderLate
namespace Alias29.Header
open Finset
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit

def pay (t : Tracks s) (j : ℕ) (L : Finset ℕ) :=
  (univ : Finset (Fin q)).filter (fun i => (t.p i j).val ∈ L.image (key s j))

theorem site_range {n c : ℕ} (h : c ∈ pool s n ∪ shift (pool s n)) :
    c ≤ 2^(5+n) := by
  rw [Nat.pow_add]
  rcases mem_union.mp h with h|h
  · exact (pool_mem h).2.le
  · have := (pool_mem (shift_mem.mp h).2).2
    omega

theorem included {n : ℕ} {L : Finset ℕ} (t : Tracks s)
    (hl : L ⊆ pool s n ∪ shift (pool s n)) :
    pay t (5+n) L ⊆ hit t (5+n) := by
  intro i h
  obtain ⟨x,hx,e⟩ := mem_image.mp (mem_filter.mp h).2
  exact (hit_iff _ _ _).mpr ⟨_,site_range (hl hx),e⟩

theorem pay_card {n : ℕ} {L : Finset ℕ} (t : Tracks s) (hn : n ≤ 5)
    (hl : L ⊆ pool s n ∪ shift (pool s n)) :
    (marked s (5+n) L).card ≤ (pay t (5+n) L).card := by
  have he : (marked s (5+n) L).image (key s (5+n)) ⊆
      (pay t (5+n) L).image (fun i => (t.p i (5+n)).val) := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    obtain ⟨i,hi⟩ := t.cover _ _ h2
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,h1,hi.symm⟩⟩,hi⟩
  have h := (card_le_card he).trans card_image_le
  rw [card_image_of_injOn] at h
  · exact h
  · intro x hx y hy he
    have a := site_range (hl (mem_filter.mp hx).1)
    have b := site_range (hl (mem_filter.mp hy).1)
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5+n ≤ 10 by omega)
    unfold key at he
    omega

theorem at10 (t : Tracks s) :
    (lost s 10).card ≤ 2*(pay t 10 (keys10 s)).card := by
  have h := marked_bound s 10 (pool s 5) (covers s 5 5) (by decide)
  rw [← marked_total] at h
  have h1 := card_le_card (show marked s 10 (pool s 5) ⊆ marked s 10 (keys10 s)
    from filter_subset_filter _ subset_union_left)
  have h2 := card_le_card (show marked s 10 (shift (pool s 5)) ⊆ marked s 10 (keys10 s)
    from filter_subset_filter _ subset_union_right)
  have hh : (marked s 10 (keys10 s)).card ≤ (pay t 10 (keys10 s)).card :=
    pay_card (n:=5) t (by decide) Subset.rfl
  omega

structure Emissions (s : Stream q) where
  u : Fin q → ℕ → ℕ
  cover : ∀ j, ∀ x ∈ s.S j, ∃ i, u i j = x

theorem emitted (e : Emissions s) {a : ℕ} (ha : 1 ≤ a) :
    (lost s (10+a)).card ≤ ∑ i, (points s (6+a) (e.u i (11+a))).card := by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:=univ)
    (t:=fun i => points s (6+a) (e.u i (11+a))))
  intro y h
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  have hu := children_mem.mp h1
  have hcut : cut s (10+a) y := by
    by_contra hn
    exact h2 ((step s).mpr ⟨hu,hn⟩)
  unfold cut at hcut
  rw [if_neg (by omega), show 10+a+1=11+a by omega] at hcut
  obtain ⟨i,hi⟩ := e.cover _ _ hcut
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨?_,?_⟩⟩
  · unfold pool
    rw [show 6+a=5+a+1 by omega, expandAt,children_mem]
    rw [show 10+a=5+(5+a) by omega] at hu
    exact covers s 5 (5+a) hu
  · rw [hi,show 5+(6+a)=11+a by omega]
end Alias29.Header
