import Uniform2754TransportBottomDriverOuterMeterRecord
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
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family Network)
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (x k e).Record ((p k e).scene (fail k)).game r H)
def portfolio (k : K) : Family E Q where
  x e := (x k e).applyAt
  game e := ((p k e).scene (fail k)).game
  ans e := ((p k e).scene (fail k)).dist
  same e := ((p k e).scene (fail k)).law
  quiet e := ((p k e).scene (fail k)).quiet
  trial e r H := (x k e).trial _ r H (a k e r H)
  trigger e U r H L perm d := Network.tagged ((x k e).applyAt U) Q _ r H U d L perm
variable (n : K → Coin E Q → ℕ) (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)
theorem assembled
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (bills ξ Q (families Q (portfolio fail p Q x a)) k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ k, strong (fail k) → residual ξ Q (families Q (portfolio fail p Q x a)) k ≤ side k)
    (rare : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      residual ξ Q (families Q (portfolio fail p Q x a)) k ≤ side k + (law ξ Q k).ev (fun j =>
          1 - (Wide.Scan2754.tries h (values (basisValue p) Q k j).t)^(n k j)))
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law ξ Q) (values (basisValue p) Q) (driver Q (families Q (portfolio fail p Q x a))) n Q amount gap := by
  exact complete ξ fail p Q (portfolio fail p Q x a) n amount gap raw side (fun _ _ => rfl)
    decomp debit main rare other
#print axioms assembled
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
