import Uniform2754IncompletePrefixPairFlags
import Uniform2754IncompletePrefixPairFees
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

theorem sourceApart (ok : GapEdges.legal l s) : Disjoint (GapEdges.sources l s) s := by
  refine disjoint_left.mpr fun z hz hs => ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact (ok.2.2 u hu).2.2.1.ne (ok.2.2 _ hs).1

theorem chosenSub (ok : GapEdges.legal l s) : chosen l s ⊆ l.toFinset := by
  refine union_subset ?_ ok.1
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact List.mem_toFinset.mpr (ok.2.2 u hu).2.1

theorem chosenFee (ok : GapEdges.legal l s) (pair : paired l s)
    {p : ℚ} (hp : 0 < p) {B : Spot → ℚ} (hb : ∀ z, 0 ≤ B z) :
    (1/2:ℚ)^(returnCode l s).bits * (∏ z ∈ s, (p + B z)) ≤
      ∏ z ∈ chosen l s, markedFee p B z := by
  rw [chosen,prod_union (sourceApart ok),GapEdges.sources,prod_image ok.2.1,←prod_mul_distrib]
  change (1/2:ℚ)^(∑ z ∈ s, (10 - (GapEdges.fromTile l s z).1)) * _ ≤ _
  rw [←prod_pow_eq_pow_sum,←prod_mul_distrib]
  refine prod_le_prod (fun z _ => mul_nonneg (by positivity) (add_nonneg hp.le (hb z))) ?_
  intro z hz
  exact edgeFee hp hb (ok.2.2 z hz).1 (ok.2.2 z hz).2.2 (pair.1 z hz)

#print axioms chosenFee
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
