import Uniform2754HighSourceOrderedEventOrdPinRectangle

/-! Reindex paired families as subsets of the nonroot sites. This
version keeps the original joint charge, including singleton branches. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset RunChain ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable (R : ℕ → Slice) {N : ℕ}

def paired (A : Finset Pin) : Prop :=
  ∀ p ∈ A, (p.1,sh p.2) ∈ A ∨ ∃ y, (p.1,y) ∈ A ∧ sh y = p.2

def configurations := (rectangle R).powerset.filter paired

theorem pins_inj : Function.Injective (pinsOf 0 (n := N)) := by
  intro Y Z he
  funext i
  ext x
  rw [← on_day,← on_day,he]

theorem paired_pins {Y : Family N} (hy : Y ∈ middle R N 36) :
    pinsOf 0 Y ∈ configurations R := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (pins_in_rectangle R hy),?_⟩
  intro p hp
  obtain ⟨i,x,hx,rfl⟩ := mem_pinsOf.mp hp
  have hm := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2.2 i x hx
  simp only [zero_add,on_day]
  rcases hm.2 with hs|⟨y,hy,he⟩
  · exact Or.inl hs
  · exact Or.inr ⟨y,hy,he⟩

theorem configs_image (hn : 45 ≤ N) :
    (middle R N 36).image (pinsOf 0) = (configurations R).erase ∅ := by
  ext A
  constructor
  · intro ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
    refine mem_erase.mpr ⟨?_,paired_pins R hy⟩
    intro he
    have hz := (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1).1
    apply hz
    funext i
    ext x
    rw [← on_day,he]
    simp
  · intro ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    obtain ⟨hs,hp⟩ := mem_filter.mp ha
    have hsub := mem_powerset.mp hs
    let Y : Family N := fun i => univ.filter fun x => (i.val,x) ∈ A
    have hd (i : Fin (N+1)) (x : Site) : x ∈ Y i ↔ (i.val,x) ∈ A := by simp [Y]
    have he : pinsOf 0 Y = A := by
      ext p
      constructor
      · intro h
        obtain ⟨i,x,hx,rfl⟩ := mem_pinsOf.mp h
        simpa only [zero_add] using (hd i x).mp hx
      · rcases p with ⟨t,x⟩
        intro hx
        have ht := (in_rectangle R t x).mp (hsub hx)
        let i : Fin (N+1) := ⟨t,by omega⟩
        exact (on_day Y i x).mpr ((hd i x).mpr hx)
    have hout (i : Fin (N+1)) (hi : i.val ≤ 9 ∨ 46 ≤ i.val) : Y i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have ht := (in_rectangle R i.val x).mp (hsub ((hd _ _).mp hx))
      omega
    refine mem_image.mpr ⟨Y,?_,he⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,
      ?_,?_⟩,fun i hi => hout i (Or.inl hi)⟩,fun i hi => hout i (Or.inr hi)⟩
    · intro h
      apply hne
      rw [← he,h]
      ext p
      simp [mem_pinsOf]
    · rw [hout 0 (Or.inl (by simp))]
      simp [ordNodes]
    · intro i x hx
      have ha := (hd _ _).mp hx
      rw [zero_add]
      refine ⟨((in_rectangle _ _ _).mp (hsub ha)).2,?_⟩
      rcases hp _ ha with hh|⟨y,hy,he⟩
      · exact Or.inl ((hd _ _).mpr hh)
      · exact Or.inr ⟨y,(hd _ _).mpr hy,he⟩

#print axioms configs_image
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
