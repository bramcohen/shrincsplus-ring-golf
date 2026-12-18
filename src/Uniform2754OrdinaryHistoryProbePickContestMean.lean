import Uniform2754OrdinaryHistoryProbePickMatch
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



theorem contestAvg {Y : Type} [Fintype Y] (l h : Y → Scored H → ℚ) :
    (Reentry.avg fun y => contest Q z d r s (l y) (h y)) =
      contest Q z d r s (fun a => Reentry.avg (fun y => l y a))
        (fun a => Reentry.avg (fun y => h y a)) := by
  unfold contest
  dsimp only
  rw [avgPlus,meanQuote _ _ _ _ l,meanQuote _ _ _ _ h]

theorem contest2 (l h : Quad → Quad → Scored H → ℚ) :
    mean2 (fun y t => contest Q z d r s (l y t) (h y t)) =
      contest Q z d r s (fun a => mean2 (fun y t => l y t a))
        (fun a => mean2 (fun y t => h y t a)) := by
  unfold mean2
  simp_rw [contestAvg]

theorem meanSwitch {Y : Type} [Fintype Y] (f : Quad → Quad → Y → ℚ) :
    mean2 (fun y t => Reentry.avg (f y t)) =
       Reentry.avg (fun x => mean2 (fun y t => f y t x)) := by
  unfold mean2
  have h (y) := Paired.swapAvg (f y)
  simp_rw [h]
  rw [Paired.swapAvg]

#print axioms contest2
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
