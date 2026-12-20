import Uniform2754IncompleteWaveSiteStock
import Uniform2754IncompleteWaveMaskDraw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
variable {w : Path} {B i b : ℕ} {A : Finset (Fin n)} {good : Bool}

theorem siteSlot (outer : WindowOK p w B i b false A)
    (inside : good = true → i < 4 → WindowOK p w B i b true A)
    (pen : ℚ≥0) (k : Finset (Fin n) → ℚ≥0)
    (next : ∀ X ⊆ A, (∀ a ∈ X, added p w B i a) → 1 ≤ k X) :
    SlotReady capacity28 pen good i (B+i) 28 b (siteTest p w B) A k := by
  unfold SlotReady
  split
  · exact next ∅ (empty_subset _) (by simp)
  by_cases out : ∃ a ∈ A, centerAt p w B i false a
  · obtain ⟨a,ha,h⟩ := out
    have mark := centerAdded h outer.hi
    have at0 : siteAt p w B i false 0 0 a := by
      obtain ⟨r,l,m⟩ := h
      have e : r = 0 := Nat.eq_zero_of_le_zero l
      subst r
      exact m
    have sa : ({a} : Finset (Fin n)) ⊆ A := singleton_subset_iff.mpr ha
    have cont (Y : Finset (Fin n)) (sub : Y ⊆ A) (ok : ∀ y ∈ Y, added p w B i y) :
        1 ≤ k ({a} ∪ Y) := by
      apply next _ (union_subset sa sub)
      intro y hy
      rcases mem_union.mp hy with v | v
      · rw [mem_singleton.mp v]
        exact mark
      exact ok y v
    refine Or.inr ⟨{a},sa,⟨rfl,a,rfl,h⟩,?_⟩
    split
    next g =>
      have H := inside g.1 g.2.1
      by_cases has : ∃ y ∈ A, centerAt p w B i true y
      · obtain ⟨y,hy,cy⟩ := has
        have ne : y ≠ a := by
          rintro rfl
          obtain ⟨_,_,v⟩ := cy
          exact innerApart at0.2.1 v
        exact Or.inr ⟨{y},singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,by simp [ne]⟩),
          ⟨rfl,y,rfl,cy⟩,cont _ (singleton_subset_iff.mpr hy) (by simpa using centerAdded cy H.hi)⟩
      exact Or.inl ((H.stock has _ cont).restrict {a} (keepInner at0))
    exact next _ sa (by simpa using mark)
  exact Or.inl (outer.stock out k next)

#print axioms siteSlot
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
