import Uniform2754FinalGlobal21Pooled
import Uniform2754FinalGlobal21
import Uniform2754FinalGuide21Pooled
import Uniform2754FinalGuide21
import Uniform2754FinalGuideGlobal21
import Uniform2754SmallPanelComplete
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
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
/-! UNTESTED. Pooled twin: the small pool of the Panel replaces cap2 and the 5,765 pool. -/
set_option autoImplicit false
theorem fundedGuideGlobal21Pooled {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (choose : Reentry.Ordinary2754.Guide)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted (netComputed choose) 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 273258277/10^5)
    (pool : (fourPrice+threePrice+residualPrice+123/1000) + d1 ≤ 62378397285/10^7)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (global : expectedValue keys (observedWin trial win) ≤
      expectedValue keys (globalPay ξ fail p Q x a (observedWin trial win)) +
        ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (okRun : ∀ k, LocalMatches z k)
    (ideal : expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun k => (runPackets Q z opponent k).ideal) ≤ expectedValue keys (observedWin trial win)) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have cert : Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Ledger (netComputed choose) := by
    intro k n lo hi d
    obtain ⟨nn,check⟩ := netComputedLedger choose k n lo hi d
    exact ⟨nn,netChecks _ _ _ _ check⟩
  exact fundedGlobal21Pooled ξ fail p Q x a keys trial win z opponent lower g prior matchKeys trees
    high (netComputed choose) cert four three other cap1 pool low hi global okRun ideal
#print axioms fundedGuideGlobal21Pooled
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
