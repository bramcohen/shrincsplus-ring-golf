import Uniform2754OrdinaryHistoryProbePickPoint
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

theorem meanSum {Y : Type} (s : Finset Y) (f : Quad → Quad → Y → ℚ) :
    mean2 (fun y z => ∑ i ∈ s,f y z i) = ∑ i ∈ s,mean2 (fun y z => f y z i) := by
  have swap {A : Type} [Fintype A] (g : A → Y → ℚ) :
      (Reentry.avg fun a => ∑ i ∈ s,g a i) = ∑ i ∈ s,Reentry.avg (fun a => g a i) := by
    unfold Reentry.avg
    rw [sum_comm,sum_div]
  unfold mean2
  simp_rw [swap]

include outside fixedC in
theorem packetMean (A B : Chart) (x : Named D A.D B.D r b) :
    mean2 (fun y z => packet r b A B (masked d Z root score w p y z) x) =
    packet r b A B (restored d Z e C q root score) x := by
  unfold packet
  rw [meanSum]
  apply sum_congr rfl
  intro i _
  rw [meanSum]
  apply sum_congr rfl
  intro t _
  exact pointMean (A:=A) (B:=B) d Z e C q outside fixedC root score x i t

#print axioms packetMean
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
