import Uniform2754OrdinaryHistoryProbePickCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {start : H → Choice} {b : H → Run} {A B : Chart}


def pathJob (v : Vector11 → ℚ) (C : N → Center.Row p w) (q : Vector11)
    (labels : Fin n → H) (L : (D ↪ H) → H → Finset X)
    (pay : (D ↪ H) → ℚ) : Job D H := fun u i e =>
  pay u * sliceCost v C q (fun k => Wide.pairBox p (L u) w (i,e) (labels k))

theorem packetPaths (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow PairBid p w q) (labels : Fin n → H)
    (L : (D ↪ H) → H → Finset X) (pay : (D ↪ H) → ℚ) (y : Named D A.D B.D start b)
    (early : ∀ i,∃ k,labels k=(Assignment.front start b y).2 i)
    (late : ∀ i,∃ k,labels k=back start b y i)
    (member : ∀ e ∈ picks A B,∀ k,
      projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e k ∈ (a k).choices)
    (pools : ∀ k d,(a k).pool d =
      Wide.pairBox p (L (Assignment.front start b y).1) w (Assignment.clip start b y d) (labels k))
    (paid : ∀ e ∈ picks A B,
      (∏ k,(a k).pay (projected (A:=A) (B:=B) (Assignment.front start b y).2
        (back start b y) labels e k)) = pay (Assignment.front start b y).1) :
    packet start b A B (pathJob v C q labels L pay) y ≤ direct v C a := by
  apply packetDirect v low C a labels _ y early late member
  intro e he
  let u := Assignment.front start b y
  let o := Assignment.both start b y e.1 e.2
  let i := projected (A:=A) (B:=B) u.2 (back start b y) labels e
  let T := fun k => Wide.pairBox p (L u.1) w o (labels k)
  have same (k) : (a k).pool (i k)=T k := by
    rw [pools]
    exact clipBox start b y p (L u.1) w e.1 e.2 (labels k)
  apply le_of_eq
  symm
  exact (fixedCost v C a i T same).trans (congrArg (· * sliceCost v C q T) (paid e he))

#print axioms packetPaths
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
