import Uniform2754FinalRun21ActualTen
import Uniform2754FinalRun21Actual
import Uniform2754FinalGuide21Ten
import Uniform2754FinalGuide21
import Uniform2754FinalGuide21Actual
import Uniform2754ReplayVerified23
import Uniform2754ReplayWide

/-! UNTESTED. Actual-side twin of fundedGuide21Ten: the premise `four` bounds `actualFour` and already includes the fee (`(fourPrice + 123/1000)/10^6`), so the 0.123 is charged once; the hypotheses `cap1` and `pool` are those of the Panel; no ledger certificate is needed. The actual-side supplier known today, `WarmTail.close` on bramcohen/w7-warm-midpoint, concludes at 958.920 under `now : Current`, `Funded 9` and nineteen `Tight` witnesses. This variant lets the top theorem take that supplier; it does not discharge it. -/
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
open ShrincsGolf (Message)
open Projection
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
namespace KeptNet
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, Fresh.Kept.Execution (p k) (fail k) (x k) e r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
open Reentry.Ordinary2754

open scoped BigOperators
open _root_.Alias29.U2754.Images (Packet RawTable layouts unpackCoefficients fieldCount installedTransfer install request)
set_option synthInstance.maxSize 35000

open Reentry.Ordinary2754.Triple.Seam.PhysicalSum

open _root_.Alias29.Contest
open _root_.Alias29.U2754.Images.Kept (Service LocalMatches service engine programs)
open _root_.Alias29.U2754.Images.Bank (book)
open _root_.Alias29.Images.Tree (seed128)

variable (z : Service) (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size)
/-! UNTESTED. Ten twin: route23 and tenPrice replace route21 and sevenPrice, with the restated pool. -/
set_option autoImplicit false
theorem fundedGuide21ActualTen {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (choose : Reentry.Ordinary2754.Guide)
    (four : Reentry.tableCost Reentry.Ordinary2754.actualFour ≤ (fourPrice + 123/1000)/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 5000)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 138/151*(1945384271/10^5-1281644148/10^5))
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support keys, usable (fail k) →
      Fresh.Kept.Evidence (ξ k) (p k) (fail k) (x k) (a k) (observedWin trial win k))
    (okRun : ∀ k, LocalMatches z k)
    (ideal : expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun k => (runPackets Q z opponent k).ideal) ≤ expectedValue keys (observedWin trial win)) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact fundedRun21ActualTen ξ fail p Q x a keys trial win z opponent lower g prior matchKeys trees
    high four three other cap1 cap2 pool low hi receipts okRun ideal
#print axioms fundedGuide21ActualTen
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
