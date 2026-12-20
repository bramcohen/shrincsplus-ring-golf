import Uniform2754IncompletePrefixFlagTrail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

theorem flagFresh {s : Finset Spot} {z : Spot} (hz : z ∉ s) :
    Set.InjOn edgeFlag (↑(insert z s) : Set Spot) ↔
      Set.InjOn edgeFlag (s : Set Spot) ∧ edgeFlag z ∉ s.image edgeFlag := by
  constructor
  · intro h
    refine ⟨fun u hu v hv => h (mem_insert_of_mem hu) (mem_insert_of_mem hv),?_⟩
    intro use
    obtain ⟨u,hu,e⟩ := mem_image.mp use
    exact hz ((h (mem_insert_of_mem hu) (mem_insert_self _ _) e) ▸ hu)
  rintro ⟨h,fresh⟩ u hu v hv eq
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · rfl
  · exact False.elim (fresh (mem_image.mpr ⟨_,b,eq.symm⟩))
  · exact False.elim (fresh (mem_image.mpr ⟨_,a,eq⟩))
  exact h a b eq

theorem flagInsert (f : Flags → ℚ) (a : Flags) {s : Finset Spot} {z : Spot} (hz : z ∉ s) :
    finishSet f a (insert z s) =
      if edgeFlag z ∈ a then 0 else finishSet f (insert (edgeFlag z) a) s := by
  unfold finishSet
  simp only [flagFresh hz,image_insert,disjoint_insert_right,disjoint_insert_left,
    union_insert,insert_union]
  by_cases h : edgeFlag z ∈ a
  · simp [h]
  simp [h,and_assoc]

#print axioms flagInsert
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
