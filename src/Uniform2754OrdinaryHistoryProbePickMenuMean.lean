import Uniform2754OrdinaryHistoryProbePickReplace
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
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq X]
    {b : H → Run} {r : H → Choice} {A B : Chart} (d : Fin 4) (Z : H → Finset X)
    (e : N ⊕ Fin n ≃ H) (C : N → Center.Row p w) (q : Vector11)
    (outside : ∀ j,e (.inl j) ∉ eligibleLate b) (fixedC : ∀ j,Z (e (.inl j))=(C j).pool)
    (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)

open Wide.History2754.Witness.Discount (Selection)
variable (Q z : ℕ)
    (m : Paired.Mask) (x : Row H 8) (s : Selection)


include outside fixedC in
theorem menuMean :
    mean2 (fun y t => menuTotal Q z d r b m x s (masked d Z root score w p y t)) =
      menuTotal Q z d r b m x s (restored d Z e C q root score) := by
  rw [meanTotal (r:=r) (b:=b) d Q z m x s (masked d Z root score w p)]
  unfold menuTotal
  rw [actualMenus _ _ _ _ _ _ _ _ _ _ _ _ (by decide),
      actualMenus _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply congrArg (beginQuote _ _ _ _ _ _ _ _)
  funext A
  apply congrArg (quoteFine _ _ _ _ _ _)
  funext B
  apply sum_congr rfl
  intro u _
  rw [meanPacket]
  exact packetMean d Z e C q outside fixedC root score A B u

#print axioms menuMean
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
