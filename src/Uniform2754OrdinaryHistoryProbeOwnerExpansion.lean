import Uniform2754OrdinaryHistoryProbeOwnerSuffix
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

def direct (v : Vector11 → ℚ) (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) :=
    ∑ z : SampleIndex × (N → Rim.Draw Vector11), (Pool.scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,∑ y ∈ Fintype.piFinset (fun k => domain (a k)),
        (∏ k, PhysicalSum.fee v (a k) (y k)) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x (fun k => read (y k)) then (1:ℚ) else 0)

theorem expanded (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Fin (n+1) → BidRow I p w q)
    (size : Fintype.card N + (n+1) ≤ 78) :
    direct v C a ≤ (∏ i,(C i).M) *
      Signed.mix (receipt (a 0) (List.ofFn fun i : Fin n => a i.succ))
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  refine le_trans ?_ (BidRow.price v tot low left right C (a 0)
    (List.ofFn fun i : Fin n => a i.succ) (by simp only [List.length_cons,List.length_ofFn];exact size))
  unfold direct
  apply le_of_eq
  apply sum_congr rfl
  intro z _
  apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
  apply sum_congr rfl
  intro x _
  rw [←List.ofFn_succ,productDraw]
  apply sum_congr rfl
  intro y _
  simp only [exactSuffix]

#print axioms expanded
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
