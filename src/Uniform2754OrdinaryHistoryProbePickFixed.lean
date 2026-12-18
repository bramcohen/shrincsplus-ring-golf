import Uniform2754OrdinaryHistoryProbePickSlice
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


def fixed (v : Vector11 → ℚ) (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) (i : Fin n → I) :=
    ∑ z : SampleIndex × (N → Rim.Draw Vector11), (Pool.scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,∑ y ∈ fields a i,
        (∏ k, PhysicalSum.fee v (a k) (zipAtoms i y k)) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x (fun k => read (zipAtoms i y k)) then (1:ℚ) else 0)


theorem byChoice (v : Vector11 → ℚ) (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) :
    direct v C a = ∑ i ∈ atoms a, fixed v C a i := by
  unfold direct fixed
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←mul_sum,sum_comm (s := atoms a)]
  apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
  apply sum_congr rfl
  intro x _
  exact splitAtoms a (fun y =>
        (∏ k, PhysicalSum.fee v (a k) (y k)) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x (fun k => read (y k)) then (1:ℚ) else 0))

theorem fixedLow (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) {i : Fin n → I}
    (hi : i ∈ atoms a) : 0 ≤ fixed v C a i := by
  unfold fixed
  refine sum_nonneg fun z _ => mul_nonneg ?_ (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (prod_nonneg fun k _ => ?_) (by split <;> simp))
  · exact mul_nonneg (by unfold Pool.scale; positivity) (prod_nonneg fun j _ =>
      div_nonneg (low _) (by positivity))
  exact div_nonneg (mul_nonneg ((a k).low _ (Fintype.mem_piFinset.mp hi k)) (low _)) (by positivity)

#print axioms byChoice
#print axioms fixedLow
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
