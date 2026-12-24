import Uniform2754FinalRun21Ten
import Uniform2754FinalRun21
import Uniform2754FinalGlobal21
import Uniform2754ReplayVerified23
import Uniform2754ReplayMean
import Uniform2754LegacyTen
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
theorem fundedGlobal21Ten {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (C : Costs) (cert : Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Ledger C)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted C 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 5000)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 138/151*(1945384271/10^5-1281644148/10^5))
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (global : expectedValue keys (observedWin trial win) ≤
      expectedValue keys (globalPay ξ fail p Q x a (observedWin trial win)) +
        ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (okRun : ∀ k, LocalMatches z k)
    (ideal : expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun k => (runPackets Q z opponent k).ideal) ≤ expectedValue keys (observedWin trial win)) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have signed := combinedLedger C cert four three other
  have ordinary : smallBill deepRate ≤ (fourPrice+threePrice+residualPrice+123/1000)/10^6 := by
    rw [actual_split, retained_exact, le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
      add_mul, div_mul_cancel₀ _ (by norm_num), outsideSigned]
    linarith only [signed]
  have ready : ClosedHigh.Screened (fourPrice+threePrice+residualPrice+123/1000) d1 :=
    ⟨Reentry.Uniform2754.PairedLow.verified,ordinary,high⟩
  have fit := replayFitsMean Policy.route23 Policy.legacyTen Policy.tenPrice.1 Policy.tenPrice.2 ready cap2 cap1
  let supplied := fun k => Fresh.Kept.supply (p k) (fail k) (x k) (a k)
  let A := retainedRecords fail p Q x supplied
  let μ := coinLaw ξ fail p
  let coin := law μ Q
  let v := values (basisValue (base p)) Q
  let adv := driver Q (families Q A)
  obtain ⟨L,w,hw,m⟩ := strongSchedule fit (by linarith only [pool]) (Q-2) (by omega) hi
  obtain ⟨z0,r⟩ := weakSchedule fit (by linarith only [pool]) (Q-2) (by omega) hi
  refine mixed_horizon keys fail (globalPay ξ fail p Q x a (observedWin trial win)) Q low
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) ?_ ?_ ?_ _ ?_
  · intro k h
    have ok : usable (fail k) := by unfold strong at h; unfold usable; omega
    simp only [globalPay, if_pos ok]
    refine ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (sub_le_iff_le_add.mpr ?_))
    have quote := (A k).pays (μ k) L w hw
    have eq : (A k).game = (fun e => (postedMasked (basisValue (base p) k e) (fail k) h).game) :=
      funext fun e => (p k e.1).main_game _ h
    rw [eq] at quote
    have c : (A k).audit.amount (μ k) ≤ mainCost fail coin v adv Q k h L w + (A k).actual (μ k) :=
      quote
    refine c.trans (add_le_add ?_ le_rfl)
    exact (RootGame.mono (coin k) (fun i => m (postedMasked (v k i) (fail k) h) (adv k i))).trans_eq
      (RootGame.const _ _)
  · intro k ns h
    simp only [globalPay, if_pos h]
    refine ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (sub_le_iff_le_add.mpr ?_))
    have quote := (A k).pays (μ k) (2^40) z0 (.inl rfl)
    have eq : (A k).game = (fun e => Wide.Scan2754.game (Wide.data h) (basisValue (base p) k e)) :=
      funext fun e => (p k e.1).rare_game _ ns h
    rw [eq] at quote
    have c : (A k).audit.amount (μ k) ≤
        rareCost fail coin v adv (fun _ _ => 0) Q k h z0 + (A k).actual (μ k) := by
      simp only [rareCost,pow_zero,sub_self,add_zero]
      exact quote
    refine c.trans (add_le_add ?_ le_rfl)
    exact (RootGame.mono (coin k) (fun i => r h (v k i) (adv k i) 0 (Nat.zero_le _))).trans_eq
      (RootGame.const _ _)
  · intro k h
    simp only [globalPay, if_neg h]
    exact probEvent_le_one
  exact (experimentBound z (candidateRun z) opponent Q (runDomain z opponent)
    subset_union_left seed128 okRun subset_union_right).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ideal.trans global) bot_le))
#print axioms fundedGlobal21Ten
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
