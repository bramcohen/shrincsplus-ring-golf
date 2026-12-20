import Uniform2754IncompletePrefixTight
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

def basic (p : ℚ) (z : Spot) := GapEdges.aliasFee z + p * GapEdges.sourcePrice z

theorem basicNN {p : ℚ} (hp : 0 ≤ p) (z : Spot) : 0 ≤ basic p z :=
  add_nonneg (GapEdges.aliasNN z) (mul_nonneg hp (zero_le_one.trans (GapEdges.sourceOne z)))

theorem subsetProducts (l : List Spot) (S : Finset (Finset Spot)) {p : ℚ} (hp : 0 ≤ p)
    (sub : ∀ s ∈ S, s ⊆ l.toFinset) (clip : ∀ s ∈ S, clipped l s) :
    ∑ s ∈ S, (1/2:ℚ)^(returnCode l s).bits * p^(returnCode l s).degree ≤
      ∏ z ∈ l.toFinset, basic p z := by
  unfold basic
  rw [prod_add]
  have uses : S ⊆ l.toFinset.powerset := fun s hs => mem_powerset.mpr (sub s hs)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg uses (fun s _ _ => mul_nonneg
    (prod_nonneg fun z _ => GapEdges.aliasNN z)
    (prod_nonneg fun z _ => mul_nonneg hp (zero_le_one.trans (GapEdges.sourceOne z)))))
  refine sum_le_sum fun s hs => ?_
  rw [prod_mul_distrib,prod_const]
  have lim := clip s hs
  unfold clipped at lim
  refine (mul_le_mul_of_nonneg_right lim (pow_nonneg hp _)).trans (le_of_eq ?_)
  unfold returnCode
  dsimp only
  ring

#print axioms subsetProducts
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
