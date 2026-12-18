import Uniform2754OrdinaryHistoryProbePickFunding
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)
  (y : Named D early.D late.D r b) (order : Equiv.Perm (Fin (Fintype.card a.Away)))

def unitFee (u : ℕ) (g : H → Status) (j : H) (flag : Bool) :=
  let t := (Assignment.front r b y).1
  let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
  let f := offerAt u g d (fun _ => 1) (multiplier u g r b) (root t) (score t)
  ∑ x ∈ palette r b early late y j,
    preciseRates (firstOwners r b y) v u f (Assignment.clip r b y x) j flag

theorem massRatio (paid : a.Funded) (k : Fin (Fintype.card a.Away)) :
    (a.batchRow d q0 root score early late y order k).M =
      a.N (a.labels (order k)) * unitFee d root score early late y a.u a.g (a.labels (order k)) false := by
  unfold unitFee
  simp only [BidRow.M,batchRow,BidRow.localRow,BidRow.owner,BidRow.ofBox,
    one_mul,a.ratio d paid,mul_sum,v]

theorem tailRatio (paid : a.Funded) (k : Fin (Fintype.card a.Away)) :
    (a.batchRow d q0 root score early late y order k).b =
      a.N (a.labels (order k)) * unitFee d root score early late y a.u a.g (a.labels (order k)) true := by
  unfold unitFee
  simp only [BidRow.b,batchRow,BidRow.localRow,BidRow.owner,BidRow.ofBox,
    one_mul,a.ratio d paid,mul_sum,v]

#print axioms massRatio
#print axioms tailRatio
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
