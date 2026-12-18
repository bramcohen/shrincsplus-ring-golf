import Uniform2754Images
import Uniform2754FinalProgram21
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer


namespace JointServices
open _root_.Alias29.U2754.Images
variable {K Ω : Type} (keys : ProbComp K) (trial : K → ProbComp Ω) (win : K → Ω → Prop)

def packetMass (a : Packet → List ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((∏ i, packetWeight (packetGroup i) (a i)) : ℚ) : ℝ)

theorem packetMass_le (a : Packet → List ℕ) :
    packetMass a ≤ ENNReal.ofReal (biasFactor : ℝ) := by
  unfold packetMass
  simp_rw [packetWeight_eq]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (joint_le packetGroup a count))

def weightedWin (a : K → Ω → Packet → List ℕ) (k : K) : ℝ≥0∞ :=
  expectedValue (trial k) (fun o => ind (win k o) * packetMass (a k o))

theorem transferPackets (a : K → Ω → Packet → List ℕ) :
    expectedValue keys (weightedWin trial win a) ≤
      ENNReal.ofReal (biasFactor:ℝ) * expectedValue keys (observedWin trial win) := by
  rw [mul_comm, ← expectedValue_mul_const]
  apply expectedValue_mono_of_support
  intro k _
  unfold observedWin weightedWin
  rw [probEvent_eq_ev_ind, ← expectedValue_mul_const]
  apply expectedValue_mono_of_support
  intro o _
  exact mul_le_mul_of_nonneg_left (packetMass_le (a k o)) (by exact bot_le)

#print axioms transferPackets
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
