import Uniform2752SecurityImages2752
import SignLogImage2752

/-! The reader interface for the failure-log signer. Both the domain
and the win event use this submission, including its signing program. -/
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
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)

def logWin (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ) : ℝ≥0∞ :=
  Pr[fun r => r.1 = true ∧ r.2 ≤ Q | SignerLog.sub.securityExperiment a]

def logDomain (a : ShrincsGolf.Adversary SignerLog.sub.sizes) : Finset ShrincsGolf.Query :=
  _root_.Alias29.U2754.Images.Bank.book ∪ InstallGame.domain (machinePrograms SignerLog.sub) a

theorem log_book_sub (a : ShrincsGolf.Adversary SignerLog.sub.sizes) :
    _root_.Alias29.U2754.Images.Bank.book ⊆ logDomain a := subset_union_left

theorem log_domain_sub (a : ShrincsGolf.Adversary SignerLog.sub.sizes) :
    InstallGame.domain (machinePrograms SignerLog.sub) a ⊆ logDomain a := subset_union_right

structure LogReader (a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) where
  Dm : Finset ShrincsGolf.Query
  hDm : logDomain a ⊆ Dm
  Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
  Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
  Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
  Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)
  ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3
  fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2
  fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1
  fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x
  rows : RowsPremise Dm Ut Us Ub Uo
  Msg : Type
  C : Type
  [fMsg : Fintype Msg]
  [dMsg : DecidableEq Msg]
  [fC : Fintype C]
  coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C
  v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752
  adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer
  amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞
  cmp : Comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
    coin v adv (fun _ _ => 0) Q amount (fun _ => 0)
  top : logWin a Q ≤ ENNReal.ofReal (biasFactor:ℝ) *
    expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount

attribute [instance] LogReader.fMsg LogReader.dMsg LogReader.fC

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
