import Alias29ColumnStopped
import Uniform2754FinalPPay
import Uniform2754FinalPSetFlags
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

open Final2754

variable [Fintype Msg]
theorem fixedCost (he : (U).law.ev (early P a u adv q w) ≤ earlyCharge a q w) :
    (U).law.ev (Stopped.charge (game P a u) adv q (2^40) w) ≤ cost P a q w := by
  refine (RootGame.mono _ (g:=fun i =>
    q * (Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * density P a (history P a u adv q w i)) +
      early P a u adv q w i) ?_).trans ?_
  · intro i
    let z := history P a u adv q w i
    obtain ⟨l,b,_⟩ := rates (game P a u) z
    exact add_le_add ((Stopped.bounds l b q).2.trans
      (mul_le_mul_of_nonneg_left (fresh P a u z) (Nat.cast_nonneg q))) le_rfl
  rw [RootGame.add,RootGame.mul,RootGame.add,RootGame.const,RootGame.mul,density_mean]
  exact add_le_add le_rfl he

#print axioms fixedCost
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
