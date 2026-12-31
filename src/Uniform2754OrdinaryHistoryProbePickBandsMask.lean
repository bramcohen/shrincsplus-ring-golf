import Uniform2754OrdinaryHistoryProbePickBands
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
def tag (s : Bool) (l : Mask) (a : ℕ) : Band :=
 if s then 4 else if l.Nonempty then 3 else if a ≤ 3 then 0 else if a ≤ 7 then 1 else 2
def last (u k : ℕ) (C : RowCost H) (s : Bool) (l : Mask) (a : ℕ) (j : Band) :
    Witness.Strategy H := fun m g r =>
 let h := afterwards 7 g defer r
 plainKeep u 8 k h fun z =>
  if tag s l (max (max a (Paired.History2754Arrival.count g r)) (Paired.History2754Arrival.count h (Choice.plain ∘ z))) = j then
   limitedRow C m g r z else 0
def mask (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H)
    (s : Bool) (a : ℕ) (j : Band) :=
 jointSum g u 7 f l defer (Paired.History2754Arrival.kept (b:=7) k l g (afterCost 7 m (last u k C s l a j m) g)) /
  (radix 7:ℚ)^Fintype.card H
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
