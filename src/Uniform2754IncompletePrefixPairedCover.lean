import Uniform2754IncompletePrefixPaired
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
local instance : DecidableEq Outline := Classical.decEq _

def pairedSets (q : ℕ) (y : ℤ) (ab : List Spot × List Spot) :=
  (permitted q y ab).filter fun s => paired (ab.1++ab.2) s

def pairedOutlines (q L : ℕ) : Finset Outline :=
  (Icc (0:ℤ) (2048-L)).biUnion fun y =>
    (routePairs q L y).biUnion fun ab =>
      (pairedSets q y ab).image (built y ab)

def pairedCoverSet (m q L : ℕ) :=
  (pairedOutlines q L).filter fun o => ∀ z ∈ o.pattern.route, m ≤ z.1

theorem pairedCover (j : Fin 44) (k : Fin 3) (L q : ℕ) {m : ℕ}
    (small : m ≤ minAge k (j.val+1)) :
    Covers j k L q (pairedCoverSet m q L) := by
  intro d
  refine mem_filter.mpr ⟨?_,fun z hz => small.trans (markAge d z hz)⟩
  have sp := (fitsSample d).split
  have m' : d.val.start ∈ Icc (0:ℤ) (2048-L) :=
    mem_Icc.mpr ⟨sp.start,le_sub_iff_add_le.mpr sp.bound⟩
  have ok := regularMarks d
  have e : built d.val.start (d.val.left.map Cover.forget,d.val.right.map Cover.forget)
      (GapEdges.seen d.val.marks) = outline (plan d) := by
    have eq := returnCodeEq ok
    rw [marks,List.map_append] at eq
    simp only [built,List.length_map,←eq,outline,plan,marks]
  refine mem_biUnion.mpr ⟨d.val.start,m',mem_biUnion.mpr ⟨_,pairMem d,
    mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_,?_⟩,?_⟩,e⟩⟩⟩
  · simpa only [marks,List.map_append] using seenMem ok
  · simpa only [marks,List.map_append] using clipSeen ok
  · rw [e]
    simpa only [marks,List.map_append] using survivor d
  simpa only [marks,List.map_append] using pairedSeen ok

theorem pairedSub (m q L : ℕ) : pairedCoverSet m q L ⊆ reduced m q L := by
  intro o ho
  obtain ⟨hy,age⟩ := mem_filter.mp ho
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hy
  obtain ⟨ab,hab,h⟩ := mem_biUnion.mp h
  obtain ⟨s,hs,eq⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨ab,hab,
    mem_image.mpr ⟨s,(mem_filter.mp hs).1,eq⟩⟩⟩,age⟩

#print axioms pairedSub
#print axioms pairedCover
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
