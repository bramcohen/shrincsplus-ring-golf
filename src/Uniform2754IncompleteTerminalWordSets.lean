import Uniform2754IncompleteTerminalRepairCover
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
def failureAt (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n))
    (w M : ℕ) := ∀ i, i < 4 → (M.testBit i = true ↔ missed B k r b s (w+i))

theorem failedMem {w M i : ℕ} (ok : failureAt B k r b s w M) :
    i ∈ failedSlots M ↔ i < 4 ∧ missed B k r b s (w+i) := by
  rw [failedSlots,List.mem_filter,List.mem_range]
  exact and_congr_right (fun h => ok i h)

namespace Lists
variable (L : Lists B k r b s) {M N : ℕ}

theorem wordSplit (lo : 36 ≤ B) (a : failureAt B k r b s 36 M)
    (d : failureAt B k r b s 40 N) :
    L.keySet = L.owners 36 (failedSlots M) ∪ L.owners 40 (failedSlots N) ∧
    Disjoint (L.owners 36 (failedSlots M)) (L.owners 40 (failedSlots N)) := by
  have sub (w : ℕ) (I : List ℕ) : L.owners w I ⊆ L.keySet := by
    intro x hx
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
    exact (L.memKeys lo).mpr ⟨_,memLabels.mp h⟩
  constructor
  · refine Subset.antisymm ?_ (union_subset (sub ..) (sub ..))
    intro x hx
    obtain ⟨j,m,hm,rfl⟩ := (L.memKeys lo).mp hx
    have miss := (L.support _ _ hm).2
    have low := lo.trans miss.1
    have high := miss.2.1
    by_cases l : j < 40
    · have e : 36+(j-36) = j := by omega
      apply mem_union_left
      refine mem_biUnion.mpr ⟨j-36,List.mem_toFinset.mpr ((failedMem a).mpr ⟨by omega,?_⟩),?_⟩
      · rwa [e]
      rw [e]
      exact memLabels.mpr ⟨m,hm,rfl⟩
    have e : 40+(j-40) = j := by omega
    apply mem_union_right
    refine mem_biUnion.mpr ⟨j-40,List.mem_toFinset.mpr ((failedMem d).mpr ⟨by omega,?_⟩),?_⟩
    · rwa [e]
    rw [e]
    exact memLabels.mpr ⟨m,hm,rfl⟩
  apply disjoint_left.mpr
  intro x h g
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp h
  obtain ⟨j,_,v⟩ := mem_biUnion.mp g
  have small := ((failedMem a).mp (List.mem_toFinset.mp hi)).1
  exact disjoint_left.mp (L.exclusive lo (show 36+i ≠ 40+j by omega)) u v

theorem wordCover {w : ℕ} (lo : 36 ≤ B) (small : n ≤ 28)
    {e : Shape n} (eq : e.1 = readBits r B (46-B))
    (cs : ∀ i ∈ s, contact k B r (b i) (e.2 i))
    (u : Finset (Fin n)) (a : failureAt B k r b s w M) :
    coveredRows B e.1 w u e (failedSlots M) (L.owners w (failedSlots M)) :=
  L.cover lo small eq cs w u _ (List.nodup_range.filter _)
    (fun _ hi => ((failedMem a).mp hi).2)

#print axioms wordSplit
#print axioms wordCover
end Lists
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
