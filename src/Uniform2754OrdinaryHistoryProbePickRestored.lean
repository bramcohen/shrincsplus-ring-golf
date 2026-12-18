import Uniform2754OrdinaryHistoryProbePickContestMean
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



def nearMenu (a : Scored H) :=
  menuTotal Q z d r b m x s (restored (D:=a.D) d Z e C q (fun _ => none)
    (fun v => a.apply v (fun _ => 0)))

def farMenu (a : Scored H) :=
  menuTotal Q z d r b m x s (restored (D:=Unit ⊕ a.D) d Z e C q
    (fun v => some ((separate v).1 ())) (fun v => a.apply (separate v).2 (fun _ => 0)))

def rowAverage (w : Path) (p : X → Path) :=
  contest Q z d r s
    (fun a => menuTotal Q z d r b m x s (leftJob (fullBid d p w Z) a))
    (fun a => menuTotal Q z d r b m x s (rightJob (fullBid d p w Z) a))

include outside fixedC in
theorem restoredAverage :
    mean2 (fun y t => rowAverage (r:=r) (b:=b) d Z Q z m x s
      (futurePath w y t false false) p) =
      contest Q z d r s (nearMenu (r:=r) (b:=b) d Z e C q Q z m x s)
        (farMenu (r:=r) (b:=b) d Z e C q Q z m x s) := by
  unfold rowAverage
  rw [contest2]
  apply congrArg₂ (contest Q z d r s)
  · funext a
    exact menuMean (D:=a.D) (r:=r) d Z e C q outside fixedC
      (fun _ => none) (fun v => a.apply v (fun _ => 0)) Q z m x s
  funext a
  exact menuMean (D:=Unit ⊕ a.D) (r:=r) d Z e C q outside fixedC
    (fun v => some ((separate v).1 ())) (fun v => a.apply (separate v).2 (fun _ => 0)) Q z m x s

#print axioms restoredAverage
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
