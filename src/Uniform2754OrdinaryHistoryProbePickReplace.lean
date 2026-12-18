import Uniform2754OrdinaryHistoryProbePickMeanPacket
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

theorem meanMul (c : ℚ) (f : Quad → Quad → ℚ) :
    mean2 (fun y z => c * f y z) = c * mean2 f := by
  unfold mean2 Reentry.avg
  simp only [←mul_sum,mul_div_assoc]

def meanJob (g : Quad → Quad → Job D H) : Job D H :=
  fun v i t => mean2 (fun y z => g y z v i t)

theorem meanTotal (g : Quad → Quad → Job D H) :
    mean2 (fun y t => menuTotal Q z d r b m x s (g y t)) =
      menuTotal Q z d r b m x s (meanJob g) := by
  unfold menuTotal physicalMenus
  rw [meanSum]
  apply sum_congr rfl
  intro v _
  rw [meanSum]
  apply sum_congr rfl
  intro i _
  rw [meanMul,meanSum]
  apply congrArg (i.2 * ·)
  apply sum_congr rfl
  intro l _
  exact meanMul _ _

theorem meanPacket (A B : Chart) (g : Quad → Quad → Job D H) (u : Named D A.D B.D r b) :
    packet r b A B (meanJob g) u = mean2 (fun y t => packet r b A B (g y t) u) := by
  unfold packet meanJob
  rw [meanSum]
  apply sum_congr rfl
  intro i _
  rw [meanSum]

#print axioms meanTotal
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
