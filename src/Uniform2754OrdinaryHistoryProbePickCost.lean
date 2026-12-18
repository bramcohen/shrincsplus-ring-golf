import Uniform2754OrdinaryHistoryProbePickLocal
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


def sliceCost (v : Vector11 → ℚ) (C : N → Center.Row p w) (q : Vector11)
    (T : Fin n → Finset X) :=
    ∑ z : SampleIndex × (N → Rim.Draw Vector11), (Pool.scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,
      ∑ y ∈ Fintype.piFinset (fun k => (T k ×ˢ (univ : Finset PhysicalRanks.Column)) ×ˢ
           (univ : Finset Vector11)),
        (∏ k, v (y k).2 / 1020) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x
          (fun k => ((y k).1.1,(y k).1.2,(y k).2)) then (1:ℚ) else 0)

theorem fixedCost (v : Vector11 → ℚ) (C : N → Center.Row p w)
    (a : Fin n → BidRow I p w q) (i : Fin n → I) (T : Fin n → Finset X)
    (same : ∀ k,(a k).pool (i k)=T k) :
    fixed v C a i = (∏ k,(a k).pay (i k)) * sliceCost v C q T := by
  unfold fixed fields sliceCost
  simp only [same,mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hr : (fun k => PhysicalSum.read (zipAtoms i y k)) =
      (fun k => ((y k).1.1,(y k).1.2,(y k).2)) := rfl
  rw [hr]
  simp only [PhysicalSum.fee,zipAtoms,mul_div_assoc,prod_mul_distrib,mul_assoc]
  rw [mul_left_comm (Rim.drawMass v z.2) (∏ k,(a k).pay (i k)),
      mul_left_comm (Pool.scale 0) (∏ k,(a k).pay (i k))]
  all_goals first | rfl | (congr 6 <;> apply Subsingleton.elim)

#print axioms fixedCost
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
