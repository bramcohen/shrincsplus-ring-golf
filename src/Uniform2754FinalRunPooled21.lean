import Uniform2754FinalRun21
import Uniform2754SmallPanelComplete
import Uniform2754FinalFixed21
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

/-- UNTESTED. Variant of `fundedRun21` whose price block (the ordinary and deep bills with their caps and the pool)
is replaced by `Screened lo hi` with the two pooled bounds: the pair `Fits room`, `0 ≤ room + gain` handed to
`underAverage` comes from `allPagesFit`. The rational prices are `lo hi`; the two range premises on `Q` are `qLow` and `qHigh`.
All other premises are those of `fundedRun21`. -/
theorem fundedRunPooled21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {lo hi : ℚ} (screened : ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7)
    (qLow : 3 ≤ Q) (qHigh : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support keys, usable (fail k) →
      Fresh.Kept.Evidence (ξ k) (p k) (fail k) (x k) (a k) (observedWin trial win k))
    (okRun : ∀ k, LocalMatches z k)
    (ideal : expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun k => (runPackets Q z opponent k).ideal) ≤ expectedValue keys (observedWin trial win)) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  obtain ⟨room, fit, ok⟩ := _root_.Uniform2754.Small.Panel.allPagesFit screened high pool
  let supplied := fun k => Fresh.Kept.supply (p k) (fail k) (x k) (a k)
  let cost : K → ℝ≥0∞ := fun _ => ENNReal.ofReal (Expense.charge (Q-2):ℝ)
  have debit := Expense.covered fail Q cost (fun _ => 0) keys qHigh cost (fun _ => 0)
    (by intros; simp) (expectedValue_const (by simp) _).le
    (by rw [expectedValue_const (by simp)]; exact bot_le)
  have paid := mean_gap_le ξ fail p Q x supplied (observedWin trial win) cost (fun _ => 0) keys
    (by
      intro k hk okk
      let r := receipts k hk okk
      letI := r.finite
      exact Fresh.Kept.measured (ξ k) (p k) (fail k) (x k) r.seed r.data r.keep (a k) r.μ r.slots
        (observedWin trial win k) okk r.hs r.ho r.hk r.paid) debit
  have cmp := physicalNet ξ fail p Q x supplied (observedWin trial win) (fun _ _ => probEvent_le_one)
  refine underAverage keys fail _ _ _ _ Q _ _ _ fit ok qLow qHigh (fun _ _ => Nat.zero_le _)
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) cmp paid ?_
  exact (experimentBound z (candidateRun z) opponent Q (runDomain z opponent)
    subset_union_left seed128 okRun subset_union_right).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ideal bot_le))
#print axioms fundedRunPooled21

/-- UNTESTED. Forwarding variant of `fundedGuide21`: with the price block given as `Screened lo hi` and the two pooled bounds there is no `choose` left to build a ledger from, so this has the statement of `fundedRunPooled21` and forwards to it. -/
theorem fundedGuidePooled21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {lo hi : ℚ} (screened : ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7)
    (qLow : 3 ≤ Q) (qHigh : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support keys, usable (fail k) →
      Fresh.Kept.Evidence (ξ k) (p k) (fail k) (x k) (a k) (observedWin trial win k))
    (okRun : ∀ k, LocalMatches z k)
    (ideal : expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun k => (runPackets Q z opponent k).ideal) ≤ expectedValue keys (observedWin trial win)) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact fundedRunPooled21 ξ fail p Q x a keys trial win z opponent lower g prior matchKeys trees screened high pool qLow qHigh
    receipts okRun ideal
#print axioms fundedGuidePooled21

variable {J : Type} [Fintype J] [DecidableEq J]
    (sites : SecretKey → Experiment.Placement ↥(runDomain z opponent) J)

/-- UNTESTED. `fundedResampled21` with the price block replaced as in `fundedRunPooled21`; the premises `choose`, `four`, `three`, `other`, `cap1`, `cap2` and the old `high` are replaced by `screened`, `high`, `pool`. -/
theorem fundedResampledPooled21
    (dist : RunKey z opponent → Law E)
    (basis : RunKey z opponent → E → Physical.Basis)
    (dispatch : RunKey z opponent → E → Dispatch Q)
    (exec : ∀ k e r H, Fresh.Kept.Execution (basis k) (fixedFailures z opponent k) (dispatch k) e r H)
    {lo hi : ℚ} (screened : ClosedHigh.Screened lo hi)
    (high : hi ≤ 273258277/10^5) (pool : lo+hi ≤ 62378397285/10^7)
    (qLow : 3 ≤ Q) (qHigh : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support (original (runDomain z opponent)), usable (fixedFailures z opponent k) →
      Fresh.Kept.Evidence (dist k) (basis k) (fixedFailures z opponent k) (dispatch k) (exec k)
        (Pr[InstallGame.wins Q | refreshedTrial z opponent sites k]))
    (okRun : ∀ k, LocalMatches z k) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine fundedRunPooled21 dist (fixedFailures z opponent) basis Q dispatch exec (original (runDomain z opponent))
    (refreshedTrial z opponent sites) (fun _ => InstallGame.wins Q) z opponent
    (fun k => pure k) (fixedFailures z opponent) ?_ ?_ (fixedForest z opponent) screened high pool qLow qHigh
    receipts okRun (refreshedMean Q z opponent sites).le
  · simp
  · intro k t ht
    have eq : t = k := by simpa using ht
    rw [eq]
#print axioms fundedResampledPooled21
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
