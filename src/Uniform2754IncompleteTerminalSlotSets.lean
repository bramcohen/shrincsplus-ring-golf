import Uniform2754IncompleteTerminalLayout
import Uniform2754IncompleteTerminalCapacity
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open Partial
theorem memLabels {xs : List (Mark (Fin n))} {i : Fin n} :
    i ∈ labels xs ↔ ∃ m ∈ xs, m.key = i := by
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨_,List.get_mem xs j,rfl⟩
  rintro ⟨m,hm,rfl⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
  exact mem_image_of_mem (keysAt xs) (mem_univ j)

namespace Lists
variable (L : Lists B k r b s)

def owners (w : ℕ) (I : List ℕ) :=
  I.toFinset.biUnion (fun i => labels (L.row (w+i)))

theorem ownersSub (w : ℕ) (I : List ℕ) : L.owners w I ⊆ s := by
  intro x hx
  obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨m,hm,rfl⟩ := memLabels.mp h
  exact (L.support _ m hm).1

theorem exclusive (lo : 36 ≤ B) {i j : ℕ} (ne : i ≠ j) :
    Disjoint (labels (L.row i)) (labels (L.row j)) := by
  apply disjoint_left.mpr
  intro x a b'
  obtain ⟨m,hm,rfl⟩ := memLabels.mp a
  obtain ⟨l,hl,eq⟩ := memLabels.mp b'
  have hi := (L.support _ _ hm).2
  have hj := (L.support _ _ hl).2
  have u := outsideRepair (lo.trans hi.1) hi.2.1 (L.present _ hi) hm
  have v := outsideRepair (lo.trans hj.1) hj.2.1 (L.present _ hj) hl
  rw [eq] at v
  have z := EndWord.outerUnique u v
  have := hi.1
  have := hj.1
  omega

theorem ownersCons (lo : 36 ≤ B) (w i : ℕ) {I : List ℕ} (h : i ∉ I) :
    L.owners w (i::I) \ labels (L.row (w+i)) = L.owners w I := by
  have dis : Disjoint (labels (L.row (w+i))) (L.owners w I) := by
    apply disjoint_left.mpr
    intro x a b'
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp b'
    exact disjoint_left.mp (L.exclusive lo (show w+i ≠ w+j from by
      intro eq
      have e : i = j := by omega
      exact h (e.symm ▸ List.mem_toFinset.mp hj))) a hx
  ext x
  rw [mem_sdiff]
  constructor
  · rintro ⟨a,c⟩
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp a
    rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl | hj'
    · exact (c hx).elim
    exact mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr hj',hx⟩
  intro a
  refine ⟨?_,fun v => disjoint_left.mp dis v a⟩
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp a
  exact mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hj)),hx⟩

#print axioms ownersCons
end Lists
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
