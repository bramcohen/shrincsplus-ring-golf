import Uniform2754FinalBoard21ActualTen
import Uniform2754FinalBoard21Actual
import Uniform2754FinalRun21Ten
import Uniform2754FinalRun21
import Uniform2754FinalRun21Actual
import Uniform2754ReplayVerified23
import Uniform2754ReplayMean
import Uniform2754LegacyTen

/-! UNTESTED. Actual-side twin of fundedRun21Ten: the premise `four` bounds `actualFour` and already includes the fee (`(fourPrice + 123/1000)/10^6`), so the 0.123 is charged once; the hypotheses `cap1` and `pool` are those of the Panel; no ledger certificate is needed. The actual-side supplier known today, `WarmTail.close` on bramcohen/w7-warm-midpoint, concludes at 958.920 under `now : Current`, `Funded 9` and nineteen `Tight` witnesses. This variant lets the top theorem take that supplier; it does not discharge it. -/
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
theorem fundedRun21ActualTen {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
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
  have signed := combinedLedgerActual four three other
  have ordinary : smallBill deepRate ≤ (fourPrice+threePrice+residualPrice+123/1000)/10^6 := by
    rw [actual_split, retained_exact, le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
      add_mul, div_mul_cancel₀ _ (by norm_num), outsideSigned]
    linarith only [signed]
  have ready : ClosedHigh.Screened (fourPrice+threePrice+residualPrice+123/1000) d1 :=
    ⟨Reentry.Uniform2754.PairedLow.verified,ordinary,high⟩
  have fit := replayFitsMean Policy.route23 Policy.legacyTen Policy.tenPrice.1 Policy.tenPrice.2 ready cap2 cap1
  let supplied := fun k => Fresh.Kept.supply (p k) (fail k) (x k) (a k)
  let cost : K → ℝ≥0∞ := fun _ => ENNReal.ofReal (Expense.charge (Q-2):ℝ)
  have debit := Expense.covered fail Q cost (fun _ => 0) keys hi cost (fun _ => 0)
    (by intros; simp) (expectedValue_const (by simp) _).le
    (by rw [expectedValue_const (by simp)]; exact bot_le)
  have paid := mean_gap_le ξ fail p Q x supplied (observedWin trial win) cost (fun _ => 0) keys
    (by
      intro k hk ok
      let r := receipts k hk ok
      letI := r.finite
      exact Fresh.Kept.measured (ξ k) (p k) (fail k) (x k) r.seed r.data r.keep (a k) r.μ r.slots
        (observedWin trial win k) ok r.hs r.ho r.hk r.paid) debit
  have cmp := physicalNet ξ fail p Q x supplied (observedWin trial win) (fun _ _ => probEvent_le_one)
  refine underAverage keys fail _ _ _ _ Q _ _ _ fit ?_ low hi (fun _ _ => Nat.zero_le _)
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) cmp paid ?_
  · linarith only [pool]
  exact (experimentBound z (candidateRun z) opponent Q (runDomain z opponent)
    subset_union_left seed128 okRun subset_union_right).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ideal bot_le))
#print axioms fundedRun21ActualTen
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
