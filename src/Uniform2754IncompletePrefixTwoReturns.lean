import Uniform2754IncompletePrefixOutline
import Uniform2754ChainRepairGapPairs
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

theorem twoReturns (ok : GapEdges.Regular xs) : (GapEdges.seen xs).card ≤ 2 := by
  have matchOK := ok.matching
  refine le_trans (b := (univ : Finset Bool).card) ?_ (by simp)
  refine card_le_card_of_injOn (fun z : Spot => decide (z.2 < 512)) (fun _ _ => mem_univ _) ?_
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

theorem routeLength (ok : GapEdges.Regular xs) : xs.length ≤ q+2 := by
  have sub := ok.subset
  have count := congrArg Finset.card ok.firsts
  rw [card_image_of_injOn ok.headInj,card_sdiff_of_subset sub,
    List.toFinset_card_of_nodup ok.nd,List.length_map] at count
  have bound : (Uniform2754.HighSource.owners xs).card ≤ q :=
    (card_le_univ _).trans (by simp)
  have := twoReturns ok
  omega

#print axioms routeLength
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
