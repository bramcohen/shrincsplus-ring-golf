import Uniform2754OrdinaryHistoryProbePickBandsSends
import Uniform2754OrdinaryHistoryRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

open PhysicalRanks

theorem rankOnce (b : Fin 11) (r : H → Choice) (m : Mask) :
    (∑ z,avg (fun t => Masks.ind (matchesMask b.val m r z t))) /
      (radix b.val:ℚ)^Fintype.card H = History2754.coeff b r m := by
  rw [← History2754.coeffEq,avgProd]
  have eq (z : H → Fin (radix b.val)) (t : Fin (radix b.val)) :
      maskOf b r (z,t) = m ↔ matchesMask b.val m r z t := by
    simp only [maskOf,Finset.ext_iff,mem_filter,mem_univ,true_and,matchesMask]
    exact forall_congr' fun _ => by tauto
  simp only [eq,avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

def transition (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask)
    (r : H → Run) :=
  (paidSend g u b.val r 0 + paidSend g u b.val r 2)/2 *
    History2754.coeff b (Choice.plain ∘ r) m

theorem jointRanks (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (f : Fin 4 → Bool)
    (Y : (H → Choice) → ℚ) :
    jointSum g u b.val f ∅ defer
      (fun r z => avg (fun t => Masks.ind (matchesMask b.val m r z t)) * Y r)
      / (radix b.val:ℚ)^Fintype.card H =
    ∑ r ∈ Wide.available u b.val g,transition g u b m r * Y (Choice.plain ∘ r) := by
  rw [emptyJoint,sum_div]
  refine sum_congr rfl fun r _ => ?_
  dsimp only [Function.comp_apply]
  rw [← mul_sum,←sum_mul,transition,←sends,←rankOnce]
  ring

#print axioms jointRanks
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
