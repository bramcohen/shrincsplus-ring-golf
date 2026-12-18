import Uniform2754OrdinaryHistoryProbePoolDynamic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


namespace BidRow
variable {X I N : Type} {p : X → Path} {w : Path} {q : Vector11}

def receiptRest : List (BidRow I p w q) → List (ℚ × ℚ)
  | [] => []
  | a::L => (max a.M ((32+6*((L.length+1:ℕ):ℚ))*a.b),a.b) :: receiptRest L

def receipt (a : BidRow I p w q) (L : List (BidRow I p w q)) :=
  (max a.M (12*a.b),a.b) :: receiptRest L

theorem exposed (a : BidRow I p w q) (k : ℚ) :
    unspent (fees (a.bump k))=(max a.M (k*a.b),a.b) := by
  simp only [unspent,fees,bumpMass,bumpB,sub_add_cancel]

theorem recordedRest (L : List (BidRow I p w q)) :
    ((prepare L).map fees).map unspent = receiptRest L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [prepare,List.map_cons,List.map_cons,exposed,ih,receiptRest]

theorem recordedFees (a : BidRow I p w q) (L : List (BidRow I p w q)) :
    ((reserve a L).map fees).map unspent = receipt a L := by
  rw [reserve,List.map_cons,List.map_cons,exposed,recordedRest,receipt]

theorem price [Fintype N] [DecidableEq N] (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : BidRow I p w q)
    (L : List (BidRow I p w q))
    (size : Fintype.card N + (a::L).length ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw Vector11), (scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,draws v (a::L)
        (fun y => if Center.suffix (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (target (futureTargets w q) z.1) x y then 1 else 0)) ≤
      (∏ i,(C i).M) * Signed.mix (receipt a L)
        (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) 0 := by
  rw [←recordedFees]
  exact dynamic v tot low left right C a L size

#print axioms price
end BidRow
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
