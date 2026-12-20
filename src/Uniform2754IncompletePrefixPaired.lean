import Uniform2754IncompletePrefixRestricted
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
variable {xs : OrbitLimits.Demand q}

def paired (l : List Spot) (s : Finset Spot) :=
  (∀ z ∈ s, GapEdges.charge (GapEdges.fromTile l s z) ≤
    GapEdges.sourcePrice (GapEdges.fromTile l s z) * GapEdges.aliasFee z) ∧
  Set.InjOn (fun z : Spot => decide (z.2 < 512)) (s : Set Spot)

theorem pairedSeen (ok : GapEdges.Regular xs) :
    paired (xs.map Cover.forget) (GapEdges.seen xs) := by
  constructor
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have eq := ok.locate (GapEdges.lateSpec ha).1
    rw [(GapEdges.lateSpec ha).2.1] at eq
    rw [GapEdges.here,eq]
    exact ok.tightPair ha
  have matchOK := ok.matching
  intro u hu v hv eq
  have same : u.2 < 512 ↔ v.2 < 512 := by simpa using eq
  obtain ⟨_,a,sa⟩ := matchOK.2.2 u hu
  obtain ⟨_,b,sb⟩ := matchOK.2.2 v hv
  apply matchOK.2.1 hu hv
  refine ok.unique _ _ _ a b sa ?_
  refine ⟨sb.1,?_⟩
  rcases sb.2 with h|h
  · left
    refine ⟨h.1,?_⟩
    rcases sa.2 with t|t <;> omega
  exact Or.inr ⟨h.1,same.mpr h.2⟩

#print axioms pairedSeen
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
