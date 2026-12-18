import Uniform2754OrdinaryHistoryProbePickMarket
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

def batchRow (k : Fin (Fintype.card a.Away)) : BidRow PairBid p w q0 :=
  let u := (Assignment.front r b y).1
  BidRow.localRow early late y q0 a.hu a.hw a.old a.sv a.nv a.sz a.nz
    (poolSmaller (root u) (firstOwners r b y) (score u)) a.mv a.mz a.mid a.next
    (offerAt a.u a.g d a.M a.N (root u) (score u))
    (poolSelected a.hu a.hw a.v a.nz a.next a.g a.M d (root u) (firstOwners r b y) (score u))
    (a.labels (order k)) (a.noncenter (order k)) 1 zero_le_one

theorem realized :
    packet r b early late (restored d a.Z a.indexing a.centers q0 root score) y ≤
      PhysicalSum.direct uniformRank a.centers (a.batchRow d q0 root score early late y order) := by
  let u := (Assignment.front r b y).1
  exact localRealization early late y q0
    (fun v => poolAt p w d a.Z (root v) (univ.image v) (score v))
    a.hu a.hw a.old a.sv a.nv a.sz a.nz
    (poolSmaller (root u) (firstOwners r b y) (score u)) a.mv a.mz a.mid a.next
    (offerAt a.u a.g d a.M a.N (root u) (score u))
    (poolSelected a.hu a.hw a.v a.nz a.next a.g a.M d (root u) (firstOwners r b y) (score u))
    uniformRank (fun _ => by unfold uniformRank;positivity) a.centers a.labels order
    a.noncenter a.exhaustive (fun _ => 1) (fun _ => zero_le_one) (fun _ => 1) (by simp)

#print axioms realized
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
