import Uniform2754IncompletePrefixGrouped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {h : ℕ}

def areaSum (j : Fin 44) (k : Fin 3) (L q : ℕ) (V : Tilt q (j.val+1) h L) (R : Roots) (r : ℕ) :=
  ∑ b ∈ (slotsHere L h).powerset, (V.pay b : ℚ) *
    grouped (fun d : ↥(Layout.catalog j k L q) => columns (flat d) b) * spotMarks R b r

theorem groupArea (j : Fin 44) (k : Fin 3) (L q : ℕ) (V : Tilt q (j.val+1) h L) (R : Roots) (r : ℕ) :
    ∑ x : Index j k L q, (primary x).mass * V.bill R (prices x) r ≤ areaSum j k L q V R r := by
  simp only [Tilt.bill,mul_sum,areaSum]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  have nn : 0 ≤ spotMarks R b r := by
    unfold spotMarks
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by unfold labelPrice; positivity
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (groupColumns j k L q b) (show 0 ≤ (V.pay b : ℚ) by positivity)) nn
  simp only [totalColumn,NNRat.coe_one,one_mul,mul_sum,sum_mul] at e
  refine le_trans (sum_le_sum fun x _ => ?_) e
  exact le_of_eq (by ring)

#print axioms groupArea
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
