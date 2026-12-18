import Uniform2754OrdinaryHistoryProbeRimSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

theorem components (w : Path) (lo : 36 ≤ t) :
    activeAt w t = primaryAt w t ∪
        (activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t)) := by
  ext u
  have h : u ∈ (activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t)) → t < stamp u := by
    intro q
    rcases mem_union.mp q with g|g
    · exact (liveMark.mp g).1
    exact (childSide lo g).1
  rw [mem_union,primaryAt,mem_filter]
  by_cases m : t < stamp u
  · rw [←divide lo m]
    tauto
  have k : u ∈ activeAt w t → stamp u=t := by
    intro g
    exact le_antisymm (by omega) (liveMark.mp g).1
  tauto

theorem splitSum (lo : 36 ≤ t) (g : StampKey w → ℚ) :
    (∑ u ∈ activeAt w t,g u) =
      (∑ u ∈ primaryAt w t,g u) + ((∑ u ∈ activeAt w (t+1),g u) +
        ((∑ u ∈ Seam.Tree.sitesOf w lo,g u)+(∑ u ∈ exitAt w t,g u))) := by
  have e : Disjoint (primaryAt w t)
        (activeAt w (t+1) ∪ (Seam.Tree.sitesOf w lo ∪ exitAt w t)) := by
    rw [disjoint_left]
    intro u a h
    have q := (mem_filter.mp a).2
    rcases mem_union.mp h with b|b
    · have := (liveMark.mp b).1
      omega
    exact (childSide lo b).1.ne q.symm
  rw [components _ lo,sum_union e,sum_union (disjointNext lo),sum_union (disjointOut lo)]
#print axioms splitSum
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
