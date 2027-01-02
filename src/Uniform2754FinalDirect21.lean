import Uniform2754FinalOccurrence21
import Uniform2754FinalNetBudget21
import Uniform2754TransportBottomDriverOuterPhysicalDebit
import Uniform2754FinalProgram21
import Uniform2754TransportBottomDriverOuterPhysicalExpense
import Uniform2754HighSourceOrbitReviewed
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
section
section
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
    (raw : K → ℝ≥0∞) (b : K → ℚ)

theorem fundedCalibrated21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {X Y deep : ℚ}
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (charges : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide charges)
    (retained : Reentry.tableCost (Ordinary2754.precisePrice charges) ≤ X/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ Y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    {d1 d2 : ℚ}
    (highSlip : 151/138*deep ≤ 1135+d1)
    (ordinarySlip : 151/138*(X+Y+123/1000) ≤ 3738+d2)
    (total : d1+d2 ≤ 143528409/10^5)
    (highCap : 1135+d1 ≤ 151/138*2731)
    (ordinaryCap : 3738+d2 ≤ 151/138*4980)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (env : ∀ k h, Fresh.Environment (ξ k) (p k) (fail k) (x k) (a k)
      (observedWin trial win k) (raw k) (b k) h)
    (budget : expectedValue keys (rest fail raw b) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*roomLeft:ℚ):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have cmp := calibrated ξ fail p Q x a (observedWin trial win) (used fail Q raw b) raw b env
    (debit_ok fail Q raw b) (fun _ _ => probEvent_le_one)
  exact fundedSlips21 keys fail _ _ _ _ Q _ _ actual lower g prior matchKeys trees
    guide ledger charges checks retained others high highSlip ordinarySlip total highCap ordinaryCap
    low hi (fun _ _ => Nat.zero_le _) cmp (total_ok fail Q raw b keys budget) top
#print axioms fundedCalibrated21
end

variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
variable (amount raw : K → ℝ≥0∞) (b : K → ℚ)

def physicalGap (k : K) : ℝ≥0∞ :=
  if usable (fail k) then
    let F := records fail p Q x a k
    let μ := coinLaw ξ fail p k
    amount k - ENNReal.ofReal ((F.audit.amount μ - F.actual μ : ℚ) : ℝ)
  else 0

theorem gap_le_used (k : K)
    (env : ∀ h, Fresh.Environment (ξ k) (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h) :
    physicalGap ξ fail p Q x a amount k ≤ used fail Q raw b k := by
  unfold physicalGap
  split
  · rename_i ok
    obtain ⟨dc,side⟩ := Fresh.account (ξ k) (p k) (fail k) (x k) (a k) (env ok)
    refine (net_le _ _ _).trans ((add_le_add ?_ ?_).trans (debit_ok fail Q raw b k ok))
    · exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr side)
    · exact tsub_le_iff_right.mpr (dc.trans_eq (add_comm _ _))
  · exact bot_le

theorem physicalNet
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law (coinLaw ξ fail p) Q) (values (basisValue (base p)) Q)
      (driver Q (families Q (records fail p Q x a))) (fun _ _ => 0) Q amount (physicalGap ξ fail p Q x a amount) := by
  let A := records fail p Q x a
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
    Fresh.Environment (ξ k) (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h)
    (budget : expectedValue keys (rest fail raw b) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*roomLeft:ℚ):ℝ)) :
    expectedValue keys (physicalGap ξ fail p Q x a amount) ≤
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
  refine le_trans ?_ (total_ok fail Q raw b keys budget)
  apply expectedValue_mono_of_support
  intro k hk
  exact gap_le_used ξ fail p Q x a amount raw b k (env k hk)

#print axioms mean_gap_le
theorem fundedPhysicalNet21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {X Y deep : ℚ}
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (charges : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide charges)
    (retained : Reentry.tableCost (Ordinary2754.precisePrice charges) ≤ X/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ Y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    {d1 d2 : ℚ}
    (highSlip : 151/138*deep ≤ 1135+d1)
    (ordinarySlip : 151/138*(X+Y+123/1000) ≤ 3738+d2)
    (total : d1+d2 ≤ 143528409/10^5)
    (highCap : 1135+d1 ≤ 151/138*2731)
    (ordinaryCap : 3738+d2 ≤ 151/138*4980)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (budget : expectedValue keys (physicalGap ξ fail p Q x a (observedWin trial win)) ≤
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have cmp := physicalNet ξ fail p Q x a (observedWin trial win) (fun _ _ => probEvent_le_one)
  exact fundedSlips21 keys fail _ _ _ _ Q _ _ actual lower g prior matchKeys trees
    guide ledger charges checks retained others high highSlip ordinarySlip total highCap ordinaryCap
    low hi (fun _ _ => Nat.zero_le _) cmp budget top
#print axioms gap_le_used
#print axioms fundedPhysicalNet21
end

section
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
variable (amount raw : K → ℝ≥0∞) (b : K → ℚ)


namespace Expense

def available (q : ℕ) : ℚ := (q:ℚ)*roomLeft-charge q

theorem available_floor (q : ℕ) (hi : q ≤ 2^127) :
    (q:ℚ)*(8749/1000*atom + 3/2^272) ≤ available q := by
  have e : roomLeft = 17*atom + 3/2^272 := by decide +kernel
  rw [available,e]
  linarith only [charge_fit q hi]

theorem charge_nonneg (q : ℕ) : 0 ≤ charge q := by
  have r := rates.2.1
  unfold charge atom
  cases q with
  | zero => simp
  | succ q =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    positivity

variable (keys : ProbComp K)

theorem covered (hi : Q-2 ≤ 2^127)
    (staged extra : K → ℝ≥0∞)
    (split : ∀ k ∈ support keys, usable (fail k) →
      ENNReal.ofReal (b k : ℝ) + raw k ≤ staged k + extra k)
    (stage : expectedValue keys staged ≤ ENNReal.ofReal (charge (Q-2) : ℝ))
    (left : expectedValue keys extra ≤ ENNReal.ofReal (available (Q-2) : ℝ)) :
    expectedValue keys (rest fail raw b) ≤
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*roomLeft:ℚ):ℝ) := by
  have room : 0 ≤ available (Q-2) := by
    apply le_trans _ (available_floor _ hi)
    unfold atom
    positivity
  have h : expectedValue keys (rest fail raw b) ≤
      expectedValue keys staged + expectedValue keys extra := by
    rw [←expectedValue_add]
    apply expectedValue_mono_of_support
    intro k hk
    unfold rest
    split
    · exact split k hk (by assumption)
    · exact bot_le
  refine h.trans ((add_le_add stage left).trans ?_)
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (charge_nonneg _)) (Rat.cast_nonneg.mpr room),
      ←Rat.cast_add, available, add_sub_cancel]
end Expense
#print axioms Expense.covered
#print axioms Expense.available_floor
end

variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
    (raw : K → ℝ≥0∞) (b : K → ℚ)

theorem fundedReviewed21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {X Y : ℚ}
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (charges : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide charges)
    (retained : Reentry.tableCost (Ordinary2754.precisePrice charges) ≤ X/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ Y/10^6)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) + OrbitReviewed.increase true k.val (i+1) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((Reentry.Uniform2754.HighSource.allocation k.val (e+1)).late : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve)
    (pool : X + Y + 123/1000 ≤ 467218678/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (env : ∀ k ∈ support keys, ∀ h, Fresh.Environment (ξ k) (p k) (fail k) (x k) (a k)
      (observedWin trial win k) (raw k) (b k) h)
    (staged remainder : K → ℝ≥0∞)
    (split : ∀ k ∈ support keys, usable (fail k) →
      ENNReal.ofReal (b k : ℝ) + raw k ≤ staged k + remainder k)
    (stage : expectedValue keys staged ≤ ENNReal.ofReal (Expense.charge (Q-2) : ℝ))
    (left : expectedValue keys remainder ≤ ENNReal.ofReal (Expense.available (Q-2) : ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have high := OrbitReviewed.priced true false false 1093 OrbitReviewed.reviewed extra early
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using complete)
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using late) corr
  have debit := Expense.covered fail Q raw b keys hi staged remainder split stage left
  have paid := mean_gap_le ξ fail p Q x a (observedWin trial win) raw b keys env debit
  refine fundedPhysicalNet21 ξ fail p Q x a keys actual trial win lower g prior matchKeys trees
    guide ledger charges checks retained others high
    (d1:=151/138*1093-1135) (d2:=151/138*(467218678/10^5)-3738)
    ?_ ?_ ?_ ?_ ?_ low hi paid top
  · decide +kernel
  · linarith only [pool]
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms fundedReviewed21
end

variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Inputs ((p k e.1).scene (fail k)).game r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
    (raw : K → ℝ≥0∞) (b : K → ℚ)

open Reentry.Ordinary2754
theorem fundedOccurrence21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {X Y : ℚ}
    (retained : Reentry.tableCost actualFour ≤ X/10^6)
    (others : Reentry.tableCost otherLayers ≤ Y/10^6)
    (extra : Fin 3 → ℕ → ℚ) (early : ∀ k i, i < 98 → EarlyQuote k (i+1) (extra k i))
    (complete : ∀ k i (h : i < 98), (early k i h).complete ≤
      ((OrbitPrices.reduced k.val (i+1) + OrbitReviewed.increase true k.val (i+1) : ℕ):ℚ) / 2^20)
    (late : ∀ k e, e < 98 → grouped k e ≤
      (((Reentry.Uniform2754.HighSource.allocation k.val (e+1)).late : ℕ):ℚ) / 2^20)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, extra k i) ≤ OrbitPrices.reserve)
    (pool : X + Y ≤ 467218678/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (env : ∀ k ∈ support keys, ∀ h, Fresh.Environment (ξ k) (p k) (fail k) (x k) (a k)
      (observedWin trial win k) (raw k) (b k) h)
    (staged remainder : K → ℝ≥0∞)
    (split : ∀ k ∈ support keys, usable (fail k) →
      ENNReal.ofReal (b k : ℝ) + raw k ≤ staged k + remainder k)
    (stage : expectedValue keys staged ≤ ENNReal.ofReal (Expense.charge (Q-2) : ℝ))
    (left : expectedValue keys remainder ≤ ENNReal.ofReal (Expense.available (Q-2) : ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have high := OrbitReviewed.priced true false false 1093 OrbitReviewed.reviewed extra early
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using complete)
    (by simpa only [Bool.false_eq_true, if_false,Nat.sub_zero] using late) corr
  have debit := Expense.covered fail Q raw b keys hi staged remainder split stage left
  have paid := mean_gap_le ξ fail p Q x a (observedWin trial win) raw b keys env debit
  have ready : ClosedHigh.Screened (X+Y) 1093 :=
    ⟨Reentry.Uniform2754.PairedLow.verified,actual_pooled retained others,high⟩
  have fit := replayFits Policy.route21 Policy.sevenPrice.1 ready
    (by linarith only [pool]) (by decide +kernel)
  have cmp := physicalNet ξ fail p Q x a (observedWin trial win) (fun _ _ => probEvent_le_one)
  refine underAverage keys fail _ _ _ _ Q _ _ actual fit ?_ low hi (fun _ _ => Nat.zero_le _)
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) cmp paid top
  linarith only [pool]
#print axioms fundedOccurrence21
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
