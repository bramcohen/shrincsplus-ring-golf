import Uniform2754FinalBalance21
import Uniform2754TransportBottomDriverOuterPhysicalKeptMeasured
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
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
namespace KeptNet
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H)
variable (amount raw : K → ℝ≥0∞) (b : K → ℚ)

def physicalGap (k : K) : ℝ≥0∞ :=
  if usable (fail k) then
    let F := retainedRecords fail p Q x a k
    let μ := coinLaw ξ fail p k
    amount k - ENNReal.ofReal ((F.audit.amount μ - F.actual μ : ℚ) : ℝ)
  else 0

theorem gap_le_used (k : K)
    (env : ∀ h, Fresh.Kept.Environment (ξ k) (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h) :
    physicalGap ξ fail p Q x a amount k ≤ used fail Q raw b k := by
  unfold physicalGap
  split
  · rename_i ok
    obtain ⟨dc,side⟩ := Fresh.Kept.account (ξ k) (p k) (fail k) (x k) (a k) (env ok)
    refine (net_le _ _ _).trans ((add_le_add ?_ ?_).trans (debit_ok fail Q raw b k ok))
    · exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr side)
    · exact tsub_le_iff_right.mpr (dc.trans_eq (add_comm _ _))
  · exact bot_le

theorem physicalNet
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law (coinLaw ξ fail p) Q) (values (basisValue (base p)) Q)
      (driver Q (families Q (retainedRecords fail p Q x a))) (fun _ _ => 0) Q amount (physicalGap ξ fail p Q x a amount) := by
  let A := retainedRecords fail p Q x a
  let μ := coinLaw ξ fail p
  have pass (k : K) (ok : usable (fail k)) (z : ℚ) (c : (A k).audit.amount (μ k) ≤ z + (A k).actual (μ k)) :
      amount k ≤ ENNReal.ofReal (z:ℝ) + physicalGap ξ fail p Q x a amount k := by
    rw [physicalGap,if_pos ok,add_comm]
    have h := ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (sub_le_iff_le_add.mpr c))
    exact tsub_le_iff_right.mp (tsub_le_tsub le_rfl h)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    have ok : usable (fail k) := by unfold strong at h; unfold usable; omega
    apply pass k ok
    have quote := (A k).pays (μ k) L w hl
    have eq : (A k).game = (fun e => (postedMasked (basisValue (base p) k e) (fail k) h).game) :=
      funext fun e => (p k e.1).main_game _ h
    rw [eq] at quote
    exact quote
  intro w k ns h
  apply pass k h
  simp only [rareCost,pow_zero,sub_self,add_zero]
  have quote := (A k).pays (μ k) (2^40) w (.inl rfl)
  have eq : (A k).game = (fun e => Wide.Scan2754.game (Wide.data h) (basisValue (base p) k e)) :=
    funext fun e => (p k e.1).rare_game _ ns h
  rw [eq] at quote
  exact quote
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
theorem mean_gap_le (env : ∀ k ∈ support keys, ∀ h,
    Fresh.Kept.Environment (ξ k) (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h)
    (budget : expectedValue keys (rest fail raw b) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*roomLeft:ℚ):ℝ)) :
    expectedValue keys (physicalGap ξ fail p Q x a amount) ≤
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
  refine le_trans ?_ (total_ok fail Q raw b keys budget)
  apply expectedValue_mono_of_support
  intro k hk
  exact gap_le_used ξ fail p Q x a amount raw b k (env k hk)

#print axioms mean_gap_le
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
open Reentry.Ordinary2754
theorem fundedOccurrence21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    (pool : (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) ≤ 243457678/10^5)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) + OrbitReviewed.increase true k.val (i+1) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((Reentry.Uniform2754.HighSource.allocation k.val (e+1)).late : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (env : ∀ k ∈ support keys, ∀ h, Fresh.Kept.Environment (ξ k) (p k) (fail k) (x k) (a k)
      (observedWin trial win k) (ENNReal.ofReal (Expense.charge (Q-2):ℝ)) 0 h)
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have high := OrbitReviewed.priced true false false 1093 OrbitReviewed.reviewed extra early
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using complete)
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using late) corr
  let cost : K → ℝ≥0∞ := fun _ => ENNReal.ofReal (Expense.charge (Q-2):ℝ)
  have debit := Expense.covered fail Q cost (fun _ => 0) keys hi cost (fun _ => 0)
    (by intros; simp) (expectedValue_const (by simp) _).le
    (by rw [expectedValue_const (by simp)]; exact bot_le)
  have paid := mean_gap_le ξ fail p Q x a (observedWin trial win) cost (fun _ => 0) keys env debit
  have ready : ClosedHigh.Screened (467218678/10^5) 1093 :=
    ⟨Reentry.Uniform2754.PairedLow.verified,pooledSigned.mpr pool,high⟩
  have fit := replayFits Policy.route21 Policy.sevenPrice.1 ready
    (by norm_num) (by decide +kernel)
  have cmp := physicalNet ξ fail p Q x a (observedWin trial win) (fun _ _ => probEvent_le_one)
  refine underAverage keys fail _ _ _ _ Q _ _ actual fit ?_ low hi (fun _ _ => Nat.zero_le _)
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) cmp paid top
  norm_num
#print axioms fundedOccurrence21
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
