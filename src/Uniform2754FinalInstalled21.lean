import Uniform2754FinalFlexible21
import Uniform2754FinalPacketTransfer21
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

structure Installation where
  seed : BitVec 128
  domain : Finset Query
  cover : ∀ i, request seed i ∈ domain
  reward : (↥domain → BitVec 256) → ℝ
  run : RawTable → ℚ
  pay : (Packet → List ℕ) → ℚ
  nn : ∀ u ∈ layouts, 0 ≤ pay u
  perRaw : ∀ r, (𝔼 z, reward (install seed domain cover r z)) ≤ (run r:ℝ)
  cost : ∀ u ∈ layouts, (∑ r : RawTable with unpackCoefficients r = u, run r) ≤
      ((univ.filter fun r : RawTable => unpackCoefficients r = u).card : ℚ) * pay u

def Installation.value (i : Installation) := ENNReal.ofReal (𝔼 h, i.reward h)
def Installation.ideal (i : Installation) :=
  ENNReal.ofReal ((∑ u ∈ layouts, i.pay u : ℚ) / (fieldCount:ℝ))

theorem installationMean {B : Type} (prior : ProbComp B) (i : B → Installation) :
    expectedValue prior (fun b => (i b).value) ≤
      ENNReal.ofReal (biasFactor:ℝ) * expectedValue prior (fun b => (i b).ideal) := by
  rw [mul_comm, ← expectedValue_mul_const]
  apply expectedValue_mono_of_support
  intro b _
  rw [mul_comm]
  let j := i b
  exact installedTransfer j.seed j.domain j.cover j.reward j.run j.pay j.nn j.perRaw j.cost j.ideal le_rfl

theorem fundedInstalled21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {d1 d2 : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (signed : (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) +
      223761/100 ≤ d2)
    (cap1 : d1 ≤ 2731) (cap2 : d2 ≤ 4980)
    (pool : d1 + d2 ≤ 576518678/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support keys, usable (fail k) →
      Fresh.Kept.Evidence (ξ k) (p k) (fail k) (x k) (a k) (observedWin trial win k))
    {B : Type} (source : ProbComp B) (image : B → Installation)
    (ideal : expectedValue source (fun b => (image b).ideal) ≤ expectedValue keys (observedWin trial win))
    {A : Type} (realRun : ProbComp A) (success exceptional : A → Prop)
    (game : actual ≤ Pr[success | realRun])
    (bad : Pr[exceptional | realRun] ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ))
    (good : Pr[fun z => success z ∧ ¬ exceptional z | realRun] ≤
      expectedValue source (fun b => (image b).value)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have ordinary : smallBill deepRate ≤ d2 / 10^6 := by
    rw [actual_split, retained_exact, le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
      add_mul, div_mul_cancel₀ _ (by norm_num), outsideSigned]
    linarith only [signed]
  have ready : ClosedHigh.Screened d2 d1 :=
    ⟨Reentry.Uniform2754.PairedLow.verified,ordinary,high⟩
  have fit := replayFits Policy.route21 Policy.sevenPrice.1 ready cap2 cap1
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
  refine underAverage keys fail _ _ _ _ Q _ _ actual fit ?_ low hi (fun _ _ => Nat.zero_le _)
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) cmp paid ?_
  · linarith only [pool]
  refine game.trans (le_trans ?_ (add_le_add bad (good.trans ((installationMean source image).trans (mul_le_mul_of_nonneg_left ideal bot_le)))))
  simp only [probEvent_eq_ev_ind]
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support
  intro z _
  by_cases e : exceptional z
  · rw [ind_of e]
    by_cases h : success z
    · rw [ind_of h]; exact le_add_of_nonneg_right (by exact bot_le)
    · rw [ind_of_not h]; exact bot_le
  · rw [ind_of_not e, zero_add]; simp only [e, not_false_eq_true, and_true, le_refl]
#print axioms installationMean
#print axioms fundedInstalled21
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
