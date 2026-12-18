import Uniform2754HeaderLedger
import Alias29ExternalTotal
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry Reentry.Ledger2754
open _root_.Alias29.U2754.Digest
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build
open scoped ENNReal

structure Window (I K : Type) [Fintype I] [Fintype K] (q : ℕ) (p : ℚ) where
  trial : Trial I q
  row : Row
  rate : ℚ
  entry : (row,rate) ∈ AllRows.rows
  edge : row.lo ≤ q ∨ row = tightG
  x : Place → I → ℚ
  nn : ∀ j i, 0 ≤ x j i
  ν : Law K
  m : K → Mask (Fin 512)
  carry : K → Carry
  ordinary : replay actualLaw row ν m trial.tape.toLaw x carry
  y : Place → I → ℚ
  large : highReplay largeLaw row ν m carry trial.tape.toLaw y
  e : Place → I → ℚ
  hdr : ∀ j, trial.tape.ev (e j) ≤ ν.ev fun k =>
    batch (Draw2754.conditionalDraw (m k) (carry k)) (readHeader (m k) j)
      (2^40+row.cap) (fun _ => 0) default
  point : ∀ i, trial.tape.mx i ≤ max Alt131.c (sumAt (liftScore x) i / 2^127) +
    (sumAt (liftScore y) i + sumAt e i)/2^127
  early : trial.tape.ev (terminalCost trial.count.n row trial.earlyScore) ≤ q*PrefixMean.fee row
  pay : p ≤ trial.tape.cost q + trial.tape.ev (terminalCost trial.count.n row trial.earlyScore)

theorem Window.bound {I K : Type} [Fintype I] [Fintype K] {q : ℕ} {p room : ℚ}
    (u : Window I K q p) (low : 380688 ≤ q) (fit : Ledger2754.Fits room) (ok : 0 ≤ room + Draw2754.gain) :
    p ≤ allowanceAt q := by
  rw [allowanceAt,if_pos (by omega : 100 ≤ q)]
  exact (ceilingIff _ _).mpr (ledgerFunded fit ok u.trial u.entry low u.edge u.x u.nn u.ν
    u.m u.carry u.ordinary u.y u.large u.e u.hdr u.point u.early p u.pay)

#print axioms Window.bound
end
end Short2755.Primary.RootGame.Alias29.Draw2754
