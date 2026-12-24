import Uniform2754FinalPWindow2
import Uniform2754FinalWindow
import Uniform2754HeaderValid
/-! The bound of the parametric window at a scan point `P` in the interval: the twin of
`Window.bound`, with the ledger step replaced by `funded2754` and the mean condition taken
from `mean_ok`. The pooled term of `mean_ok` is dominated by `Draw2754.available`, which adds
the nonnegative `shift` term. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch
open _root_.Alias29.U2754.Digest (Place)
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
open Reentry
open Final2754
open _root_.Short2755.Primary.Grid.Join.Measure

theorem pooled_le_available (w : Row) (r : ℚ) :
    Draw2754P.pooled 22451 3200 r + Cap.F w * 2^127 ≤ Draw2754.available w r := by
  have hpool : Draw2754.pooled r = Draw2754P.pooled 22451 3200 r := by
    simp only [Draw2754.pooled, Draw2754P.pooled, Draw2754.cap]
  have hc : 0 < Draw2754.cutoff := by
    unfold Draw2754.cutoff
    exact mul_pos Draw2754.ratio_pos (by norm_num [Moment.width])
  have hs : 0 ≤ Moment.shift Draw2754.cutoff (Draw2754.meanCap r) := by
    unfold Moment.shift
    exact div_nonneg (add_nonneg (by positivity) (sq_nonneg _)) (by linarith)
  unfold Draw2754.available
  linarith

theorem Window.boundP {I K : Type} [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan P) {L M B : ℚ}
    (b : WindowBudget2 P L M B) (u : Window P I K q p) (low : 380688 ≤ q) :
    p ≤ allowanceAt q := by
  have mean' : u.trial.tape.ev u.trial.tape.mx ≤
      Alt131.c + Draw2754.available u.row u.rate / 2^127 :=
    (mean_ok hK b u).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (pooled_le_available u.row u.rate)
        (by norm_num : (0:ℚ) ≤ 2^127)))
  rw [allowanceAt, if_pos (by omega : 100 ≤ q)]
  exact (CellChoice.Prefix.ceilingIff _ _).mpr
    (CellChoice.Prefix.funded2754 u.trial u.row u.rate u.entry low u.edge mean' u.early p u.pay)

#print axioms Window.boundP
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P
