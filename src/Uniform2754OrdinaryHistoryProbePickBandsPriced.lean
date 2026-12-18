import Uniform2754OrdinaryHistoryProbePickBandsRanks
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

abbrev activations (g : H → Status) (r : H → Run) :=
  Paired.History2754Arrival.count g (Choice.plain ∘ r)

def priced (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (Y : (H → Choice) → ℚ) :=
  ∑ r ∈ Wide.available u b.val g,transition g u b m r *
    (if activations g r < k then Y (Choice.plain ∘ r) else 0)

theorem jointCut (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (f : Fin 4 → Bool)
    (Y : (H → Choice) → ℚ) :
    jointSum g u b.val f ∅ defer (Paired.History2754Arrival.kept (b:=b.val) k ∅ g
      (fun r z => avg (fun t => Masks.ind (matchesMask b.val m r z t)) * Y r))
      / (radix b.val:ℚ)^Fintype.card H = priced g u k b m Y := by
  unfold priced activations
  rw [← jointRanks g u b m f (fun r =>
    if Paired.History2754Arrival.count g r < k then Y r else 0)]
  simp only [jointSum,Paired.History2754Arrival.kept,card_empty,zero_mul,add_zero,mul_ite,mul_zero]

theorem pricedStep (g : H → Status) (u k : ℕ) (b : Fin 11) (f : Fin 4 → Bool)
    (Q : ℕ → Paired.Local H) (a : ℕ) :
    emptyStep u b.val k f Q g a = priced g u k b ∅ (fun r =>
      Q (max a (Paired.History2754Arrival.count g r)) false false (afterwards b.val g defer r)) :=
  jointCut g u k b ∅ f _

theorem pricedMask (g : H → Status) (u k : ℕ) (m : Mask) (f : Fin 4 → Bool)
    (C : RowCost H) (a : ℕ) (j : Band) :
    mask g u k f ∅ m C false a j = priced g u k 7 m (last u k C false ∅ a j m g) :=
  jointCut g u k 7 m f _

#print axioms pricedStep
#print axioms pricedMask
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
