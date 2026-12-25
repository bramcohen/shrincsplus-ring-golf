import Uniform2752LedgerCore
import Uniform2752ReplayMean
import Uniform2752FinalPJoin
import Uniform2752FinalPWitness
import Uniform2752FinalPFixedRow
set_option autoImplicit false
/-! Top-level bound of the parametric layer for every scan point. For each `P` with `InScan S P`
the short and weak prices are the interval ones (`shortWeak_interval`: `d = 6`, `B = 28688/10000`),
so the only inputs left are the window budget `WindowBudget2 S P L M B'` and the evidence at `P`
with `d = 6`. For the witnessed form `RawAux` is derived from the budget. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Final2754
open Short2755.Primary.RootGame.Alias29.Draw2752P (WindowSheet)
open CellChoice.Build.KeyTail Alt131.Bucket
open Reentry.Ledger2752 Draw2754
open Reentry Reentry.Ledger2752.ClosedHigh
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem assemble_scan (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) {L M B' : ℚ}
    (b : WindowBudget2 S P L M B') (W : WindowSheet) (link : WindowLink S P W) (low : 3 ≤ Q)
    (e : EvidenceP keys fail pay Q actual P 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  assembleP keys fail pay Q actual P hK (shortWeak_interval P hK) b W link low e

theorem witnessed_scan (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) {L M B' : ℚ}
    (b : WindowBudget2 S P L M B') (W : WindowSheet) (link : WindowLink S P W) (low : 3 ≤ Q)
    (e : WitnessP keys fail pay Q actual P 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessedP keys fail pay Q actual P hK (Strong2752P.rawAux_of_budget P hK b) (shortWeak_interval P hK) b W link low e

#print axioms assemble_scan
#print axioms witnessed_scan
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P