import Uniform2754HeaderPWindows
import Uniform2754DrawPrice
import Alias29Moment
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29HighReplay
import Alias29ExternalFees
import Alias29ExternalTotal
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build
open scoped ENNReal
structure Window (P : _root_.Alias29.U2754.DigestP.Point) (B I K : Type) [Fintype B] [Fintype I] [Fintype K]
  (q : ℕ) (p : ℚ) where
 trial : Trial I q
 row : Row
 rate : ℚ
 entry : (row,rate) ∈ AllRows.rows
 edge : row.lo ≤ q ∨ row = tightG
 x : Place → I → ℚ
 nn : ∀ j i, 0 ≤ x j i
 ν : Law K
 m : K → Mask (Fin 512)
 g : Load.Grid B
 localLaw : Load.TableLaw g
 c : Load.Charges
 big : Load.HighLaw c
 carry : K → _root_.Alias29.U2754.DigestP.Carry P
 ordinary : replay P localLaw row ν m trial.tape.toLaw x carry
 y : Place → I → ℚ
 large : ∀ j, trial.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
  batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
   (2^40+row.cap) (fun _ => 0) default
 e : Place → I → ℚ
 hdr : ∀ j, trial.tape.ev (e j) ≤ ν.ev fun k =>
  batch (conditionalDraw P (m k) (carry k)) (readHeader P (m k) j)
   (2^40+row.cap) (fun _ => 0) default
 point : ∀ i, trial.tape.mx i ≤ max Alt131.c (sumAt (liftScore x P) i / 2^127) +
  (sumAt (liftScore y P) i + sumAt e i)/2^127
 early : trial.tape.ev (terminalCost trial.count.n row trial.earlyScore) ≤ q*PrefixMean.fee row
 pay : p ≤ trial.tape.cost q + trial.tape.ev (terminalCost trial.count.n row trial.earlyScore)
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
