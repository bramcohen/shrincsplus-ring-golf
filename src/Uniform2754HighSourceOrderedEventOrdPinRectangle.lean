import Uniform2754HighSourceOrderedEventOrdPinSharedLate
import Uniform2754HighSourceOrderedEventOrdSliceBridge2
import Uniform2754HighSourceOrderedEventSpecialDef

/-! Eliminate the family index from the residual. All nonroot sites at
dates 10 through 45 can be occupied simultaneously. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset RunChain ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable (R : ℕ → Slice)

def rectangle : Finset Pin :=
  ((Icc 10 45).product (univ : Finset Site)).filter fun p => p.2 ∉ R p.1

theorem in_rectangle (t : ℕ) (x : Site) :
    (t,x) ∈ rectangle R ↔ (10 ≤ t ∧ t ≤ 45) ∧ x ∉ R t := by
  simp [rectangle]

variable {N : ℕ}

def occupied : Family N := fun i =>
  if 10 ≤ i.val ∧ i.val ≤ 45 then univ \ R i.val else ∅

theorem occupied_iff (i : Fin (N+1)) (x : Site) :
    x ∈ occupied R i ↔ (10 ≤ i.val ∧ i.val ≤ 45) ∧ x ∉ R i.val := by
  unfold occupied
  split <;> simp_all

theorem pins_in_rectangle {Y : Family N} (hy : Y ∈ middle R N 36) :
    pinsOf 0 Y ⊆ rectangle R := by
  intro p hp
  obtain ⟨i,x,hx,rfl⟩ := mem_pinsOf.mp hp
  have ht := RunChain.support (Q := Y) (mem_insert_of_mem hy)
  have hm := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2.2 i x hx
  rw [zero_add,in_rectangle]
  refine ⟨⟨?_,?_⟩,by simpa only [zero_add] using hm.1⟩
  · by_contra! h
    rw [ht.1 i (by omega)] at hx
    exact notMem_empty _ hx
  · by_contra! h
    rw [ht.2 i (by omega)] at hx
    exact notMem_empty _ hx

theorem occupied_mem (hN : 45 ≤ N) (hR : ∀ t, ∃ x, R t ⊆ {x}) :
    occupied R ∈ middle R N 36 := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,
    ?_,?_⟩,?_⟩,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := hR 10
    have hh : sh x ∈ occupied (N := N) R ⟨10,by omega⟩ :=
      (occupied_iff _ _ _).mpr ⟨by simp,fun hm => sh_ne_self x (mem_singleton.mp (hx hm))⟩
    rw [h] at hh
    exact notMem_empty _ hh
  · simp [occupied,ordNodes]
  · intro i x hx
    obtain ⟨ht,hn⟩ := (occupied_iff _ _ _).mp hx
    rw [zero_add]
    refine ⟨hn,?_⟩
    by_cases hs : sh x ∈ R i.val
    · obtain ⟨z,hz⟩ := hR i.val
      obtain ⟨y,hy⟩ := cc_surj (cc x - 1)
      have he : sh y = x := cc_inj (by rw [cc_sh,hy,sub_add_cancel])
      refine Or.inr ⟨y,(occupied_iff _ _ _).mpr ⟨ht,?_⟩,he⟩
      intro hm
      have eq := (mem_singleton.mp (hz hs)).trans (mem_singleton.mp (hz hm)).symm
      exact sh_sh_ne x ((congrArg sh eq).trans he)
    · exact Or.inl ((occupied_iff _ _ _).mpr ⟨ht,hs⟩)
  · intro i hi
    exact if_neg (by omega)
  · intro i hi
    exact if_neg (by omega)

theorem clusters_eq (hN : 45 ≤ N) (hR : ∀ t, ∃ x, R t ⊆ {x}) :
    clusters (middle R N 36) = (rectangle R).powerset.filter fun A => 2 ≤ A.card := by
  ext A
  simp only [clusters,mem_filter,mem_groups,mem_powerset]
  refine ⟨fun ⟨⟨_,Y,hy,ha⟩,h⟩ => ⟨ha.trans (pins_in_rectangle R hy),h⟩,?_⟩
  rintro ⟨ha,h⟩
  refine ⟨⟨nonempty_iff_ne_empty.mp (card_pos.mp (by omega)),occupied R,occupied_mem R hN hR,?_⟩,h⟩
  rintro ⟨t,x⟩ hx
  have ht := (in_rectangle R t x).mp (ha hx)
  let i : Fin (N+1) := ⟨t,by omega⟩
  exact (on_day (occupied R) i x).mpr ((occupied_iff R i x).mpr ht)

#print axioms clusters_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
