import Uniform2754OrdinaryHistoryProbeOwnerNorm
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

variable [Fintype N] [DecidableEq N]

theorem raw (v : Vector11 → ℚ) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) :
    direct v C a ≤ (∏ i,(C i).M) * ((List.ofFn a).map BidRow.M).prod := by
  let m := ((List.ofFn a).map BidRow.M).prod
  have mp : 0 ≤ m := List.prod_nonneg (fun z hz => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
    exact rowLow b)
  have ms := sampleMass (N:=N) v tot
  let D := SampleIndex × (N → Rim.Draw Vector11)
  refine le_trans (b:=∑ z : D,(Pool.scale 0 * Rim.drawMass v z.2) *
    ((∏ i,(C i).M)*m)) ?_ (by rw [←sum_mul,ms,one_mul])
  unfold direct
  apply sum_le_sum
  intro z _
  have lowZ : 0 ≤ Pool.scale 0 * Rim.drawMass v z.2 :=
    mul_nonneg (by unfold Pool.scale; positivity)
      (by unfold Rim.drawMass;apply prod_nonneg; intro i _; exact div_nonneg (low _) (by norm_num))
  apply mul_le_mul_of_nonneg_left _ lowZ
  refine le_trans (b:=∑ _ ∈ Center.pool C,m) ?_
    (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (centersPaid C) mp)
  apply sum_le_sum
  intro x _
  let f := fun y => if Center.suffix (routed (futureRouting q) z.1)
      (fun u => (z.2 u).1) (fun u => (z.2 u).2)
      p (Pool.target (futureTargets w q) z.1) x y then (1:ℚ) else 0
  refine le_trans ?_ (drawsCap v tot low (List.ofFn a) f
    (fun y => by unfold f; split <;> norm_num))
  rw [productDraw]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  simp only [f,exactSuffix]

#print axioms raw
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
