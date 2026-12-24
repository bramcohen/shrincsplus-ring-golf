import Uniform2754FinalPSetFlags
import Uniform2754FinalWeak
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct
variable (P : _root_.Alias29.U2754.DigestP.Point) (a : SetData) {Msg : Type} [DecidableEq Msg]
  (u : Input P) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game P a u) adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit
local notation "C" => tapeCount (2^26) (pass P a u.t) (dist P a u.t) u.oth adv q (2^40) w.cap

open Final2754

theorem reg [Fintype Msg] (hw : w ∈ tightTable) (big : 2^48 < q) (hi : q ≤ w.hi) :
    (U).law.ev (early P a u adv q w) ≤ earlyCharge a q w := by
  rw [earlyCharge, if_neg (by omega)]
  let v : ℚ := 1/2^w.k
  let flag := marked P a u adv q w
  have hv : 0 ≤ v := by unfold v; positivity
  have pt (i : (U).I) : early P a u adv q w i ≤
      (1+v)^((C).n i)/(1+v)^(w.cap+1) + 2*PrefixMean.marks flag w.cap i := by
    unfold early leave
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (PrefixMean.markPos _ _ _))
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith) (show w.cap+1 ≤ (C).n i from h)
    next h => exact le_add_of_nonneg_of_le (by positivity) (PrefixMean.markPaid C flag _ i (le_of_not_gt h))
  apply (RootGame.mono _ pt).trans
  rw [RootGame.add,RootGame.div,RootGame.mul]

  refine add_le_add ((div_le_div_of_nonneg_right ((C).gen hv) (by positivity)).trans
    (tailBound (checked .equal w hw) hi)) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact all_marks P a u adv q w w.cap le_rfl
#print axioms reg
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
