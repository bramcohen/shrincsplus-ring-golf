import Uniform2754IncompletePrefixChosenFee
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
variable {l : List Spot} {s : Finset Spot}

theorem survivingSet (ok : GapEdges.legal l s) :
    (GapEdges.survivors l s).toFinset = (l.toFinset \ chosen l s) ∪ s := by
  ext z
  simp only [GapEdges.survivors,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
    mem_union,mem_sdiff,chosen]
  by_cases hz : z ∈ s
  · have a := List.mem_toFinset.mp (ok.1 hz)
    have b := disjoint_left.mp (sourceApart ok).symm hz
    simp [a,b,hz]
  simp [hz]

theorem remaining (ok : GapEdges.legal l s) (nd : l.Nodup) {o : Outline}
    (perm : (finalSpots o).Perm (GapEdges.survivors l s)) (F : Spot → ℚ) :
    ((finalSpots o).map F).prod =
      (∏ z ∈ l.toFinset \ chosen l s, F z) * ∏ z ∈ s, F z := by
  have dis : Disjoint (l.toFinset \ chosen l s) s :=
    disjoint_left.mpr fun _ h hs => (mem_sdiff.mp h).2 (mem_union.mpr (Or.inr hs))
  have distinct : (GapEdges.survivors l s).Nodup := nd.filter _
  rw [(perm.map F).prod_eq,←List.prod_toFinset _ distinct,survivingSet ok,prod_union dis]

#print axioms remaining
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
