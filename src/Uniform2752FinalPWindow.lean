import Uniform2752FinalPClean
import Uniform2752FinalPMeanOK4
import Uniform2752FinalPPoint
import Uniform2754FinalPReplay
import Uniform2754FinalWindow
set_option autoImplicit false
/-! Structures of the parametric window at a scan point `P`: the budget triple, the mean
condition, the combined input, and the twin of `Window` (no bound theorem here).

`MeanOK` is a TEMPORARY explicit input: it is stated for every row of `AllRows.rows` and is
to be replaced once the mean condition is derived from the budget. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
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

/-- The header reserve at `P`: the form of `HeaderP.Facts.header_forecast`. -/
def headerReserveP (S : ScanSheet) (P : _root_.Alias29.U2754.DigestP.Point) : ℚ :=
  (P.K : ℚ) / S.K0 * S.hdr

structure WindowBudget (S : ScanSheet) (P : _root_.Alias29.U2754.DigestP.Point) (a d M : ℚ) : Prop where
  total : a + d ≤ S.budget
  hd : d ≤ S.heavyCap
  mean : Draw2754P.ratio P * Reentry.actualGrid.sumFee Load.linearFee ≤ M / 10^6
  reg : Draw2754P.ratio P * Reentry.actualGrid.sumFee Load.directFee + headerReserveP S P ≤ a / 10^6
  heavy : Draw2754P.ratio P * (Reentry.actualHeavy.pooledCost + 2 / 10^16) ≤ d / 10^6

/-- TEMPORARY explicit input. -/
def MeanOK (w : Row) (r M a d : ℚ) : Prop :=
  r * a / 10^6 / 2^127 +
    r^2 * ((1 + 1/10^6) * M^2 / (2 * (Alt131.c * 2^127) * 10^6)) / (10^6 * 2^127) +
    (r * r * d / 10^6 / 2^127 + Cap.F w) ≤ Moment.Headroom.room w r / 2^127

structure WindowInput (S : ScanSheet) (P : _root_.Alias29.U2754.DigestP.Point) (a d M : ℚ) : Prop where
  budget : WindowBudget S P a d M
  raw : RawAux S
  meanOK : ∀ w r, (w, r) ∈ AllRows.rows → MeanOK w r M a d

structure Window (P : _root_.Alias29.U2754.DigestP.Point) (I K : Type) [Fintype I] [Fintype K]
    (q : ℕ) (p : ℚ) where
  trial : Trial I q
  row : Row
  rate : ℚ
  entry : (row, rate) ∈ AllRows.rows
  edge : row.lo ≤ q ∨ row = tightG
  x : Place → I → ℚ
  nn : ∀ j i, 0 ≤ x j i
  ν : Law K
  m : K → Mask (Fin 512)
  carry : K → _root_.Alias29.U2754.DigestP.Carry P
  ordinary : Draw2754P.replay P Reentry.actualLaw row ν m trial.tape.toLaw x carry
  y : Place → I → ℚ
  large : ∀ j, trial.tape.ev (y j) ≤ ν.ev fun k =>
    batch (Draw2754P.conditionalDraw P (m k) (carry k)) (largeLaw.readAt m k j)
      (2^40 + row.cap) (fun _ => 0) default
  e : Place → I → ℚ
  hdr : ∀ j, trial.tape.ev (e j) ≤ ν.ev fun k =>
    batch (Draw2754P.conditionalDraw P (m k) (carry k)) (Draw2754P.readHeader P (m k) j)
      (2^40 + row.cap) (fun _ => 0) default
  point : ∀ i, trial.tape.mx i ≤
    max Alt131.c (sumAt (Draw2754P.liftScore x P) i / 2^127) +
      (sumAt (Draw2754P.liftScore y P) i + sumAt e i) / 2^127
  early : trial.tape.ev (terminalCost trial.count.n row trial.earlyScore) ≤ q * PrefixMean.fee row
  pay : p ≤ trial.tape.cost q + trial.tape.ev (terminalCost trial.count.n row trial.earlyScore)

end
end Short2755.Primary.RootGame.Alias29.External.Final2752P