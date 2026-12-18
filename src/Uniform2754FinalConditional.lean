import Uniform2754FinalUsable
import Uniform2754FinalRoutes
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Final2754 Reentry.Ledger2754
variable {K I J Msg : Type} [Fintype I] [Fintype J] [DecidableEq Msg] [Fintype Msg]
  (keys : ProbComp K) (fail : K → Failures) (u : K → Input) (adv : K → Adv Salt Msg Answer)
  (Q : ℕ) (n : K → ℕ) (main : K → ℝ≥0∞) (actual : ℝ≥0∞)

def payment (k : K) :=
  if h : usable (fail k) then
    if strong (fail k) then main k else charge h (u k) (adv k) (Q-2) (n k)
  else 1

local notation "P" => payment fail u adv Q n main
theorem obligations (hi : Q-2 ≤ 2^127) (hn : ∀ k, n k ≤ 2^41)
    (law : Laws keys fail)
    (shorter : ∀ k, strong (fail k) → Q-2 < 380688 →
      ∃ v, P k ≤ ENNReal.ofReal (shortBill (Q-2) v:ℝ))
    (longer : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
      ∃ p : ℚ, P k ≤ ENNReal.ofReal (p:ℝ) ∧ Nonempty (Draw2754.Window I J (Q-2) p))
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys P + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))) :
    Final2754.Witness keys fail P Q actual I J := by
  refine ⟨law,shorter,longer,?_,?_,bridge⟩
  · intro k bad h
    obtain ⟨w,row,cap,paid⟩ := charge_bound h (u k) (adv k) (Q-2) (n k) hi
    refine ⟨w,(u k).t,n k,row,cap,hn k,?_⟩
    rw [payment,dif_pos h,if_neg bad]
    exact paid
  · intro k h
    rw [payment,dif_neg h]
#print axioms obligations
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
