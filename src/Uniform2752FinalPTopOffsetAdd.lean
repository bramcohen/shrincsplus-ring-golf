import Uniform2752FinalPWindow
import Uniform2752FinalPAverage
import Uniform2754FinalClean
import Uniform2754FinalPCases
import Uniform2752FinalPWeak
import Uniform2754FinalOuter
import Uniform2754FinalWeak
import Tight
import Uniform2754FinalPPay
import Uniform2754FinalPReg
import Uniform2752FinalPScan
import Uniform2754FinalPSetOmit
import Uniform2754FinalPSetFlags
import Uniform2752FinalPInterval
import Uniform2754HeaderPWindows
import Uniform2754DrawPrice
import Alias29Moment
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29HighReplay
import Alias29ExternalFees
import Uniform2752FinalPFundedOffset
import Uniform2752FinalPFundedOffPoint
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint
variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)
theorem dptEntry {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows) :
  0 < Dpt w ∧ Dpt w ≤ Draw2754P.FundedOffPointA.cutoff5713 := by
 simp only [AllRows.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
 rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
 · exact ⟨Dpt_pos_G, Dpt_le_G⟩
 · exact ⟨Dpt_pos_H, Dpt_le_H⟩
 · exact ⟨Dpt_pos_I, Dpt_le_I⟩
 · exact ⟨Dpt_pos_J, Dpt_le_J⟩
 · exact ⟨Dpt_pos_K, Dpt_le_K⟩
 · exact ⟨Dpt_pos_L, Dpt_le_L⟩
 · exact ⟨Dpt_pos_M, Dpt_le_M⟩
 · exact ⟨Dpt_pos_N, Dpt_le_N⟩
 · exact ⟨Dpt_pos_O, Dpt_le_O⟩
#print axioms dptEntry
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
