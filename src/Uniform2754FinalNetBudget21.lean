import Uniform2754FinalProgram21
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
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family Network)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (x k e).Record ((p k e).scene (fail k)).game r H)
variable (n : K → Coin E Q → ℕ) (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)

def netBill (k : K) : ℝ≥0∞ :=
  ENNReal.ofReal ((bills ξ Q (families Q (portfolio fail p Q x a)) k - side k : ℚ) : ℝ)

def shortfall (k : K) : ℝ≥0∞ :=
  if strong (fail k) ∨ usable (fail k) then amount k - netBill ξ fail p Q x a side k else 0

theorem netCompare
    (main : ∀ k, strong (fail k) → (portfolio fail p Q x a k).actual (ξ k) ≤ side k)
    (rare : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      (portfolio fail p Q x a k).actual (ξ k) ≤ side k + (law ξ Q k).ev (fun j =>
          1 - (Wide.Scan2754.tries h (values (basisValue p) Q k j).t)^(n k j)))
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail (law ξ Q) (values (basisValue p) Q) (driver Q (families Q (portfolio fail p Q x a))) n Q amount (shortfall ξ fail p Q x a amount side) := by
  have pass (k : K) (active : strong (fail k) ∨ usable (fail k)) (z : ℚ) (h : bills ξ Q (families Q (portfolio fail p Q x a)) k ≤ z + side k) :
      amount k ≤ ENNReal.ofReal (z:ℝ) + shortfall ξ fail p Q x a amount side k := by
    rw [shortfall,if_pos active,add_comm]
    have zle : netBill ξ fail p Q x a side k ≤ ENNReal.ofReal (z:ℝ) :=
      ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (sub_le_iff_le_add.mpr h))
    exact tsub_le_iff_right.mp (tsub_le_tsub le_rfl zle)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    apply pass k (Or.inl h)
    have quote := (portfolio fail p Q x a k).pays (ξ k) L w hl
    have eq : (portfolio fail p Q x a k).game = (fun e => (postedMasked (basisValue p k e) (fail k) h).game) :=
      funext fun e => (p k e).main_game _ h
    rw [eq] at quote
    exact quote.trans (add_le_add le_rfl (main k h))
  intro w k ns h
  apply pass k (Or.inr h)
  rw [rareCost,RootGame.add,add_assoc,add_comm _ (side k)]
  have quote := (portfolio fail p Q x a k).pays (ξ k) (2^40) w (.inl rfl)
  have eq : (portfolio fail p Q x a k).game = (fun e => Wide.Scan2754.game (Wide.data h) (basisValue p k e)) :=
    funext fun e => (p k e).rare_game _ ns h
  rw [eq] at quote
  exact quote.trans (add_le_add le_rfl (rare k ns h))
#print axioms netCompare
end

variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (inputs : ∀ k e r H, (x k e).Inputs ((p k e).scene (fail k)).game r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    (count : K → Coin E Q → Fin (2^41+1))
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)

def programShortfall :=
  shortfall ξ fail p Q x (fun k e r H => Dispatch.recordOf (x k e) _ r H (inputs k e r H))
    (observedWin trial win) (netSide ξ fail p Q x inputs count)

theorem net_le (z y : ℚ) (a : ℝ≥0∞) :
    a - ENNReal.ofReal ((z-y : ℚ) : ℝ) ≤ ENNReal.ofReal (y:ℝ) + (a - ENNReal.ofReal (z:ℝ)) := by
  have h : ENNReal.ofReal (z:ℝ) ≤ ENNReal.ofReal (y:ℝ) + ENNReal.ofReal ((z-y:ℚ):ℝ) := by
    rw [Rat.cast_sub]
    exact (show ENNReal.ofReal (z:ℝ) = ENNReal.ofReal ((y:ℝ)+(z-y)) by rw [add_sub_cancel]).le.trans ENNReal.ofReal_add_le
  apply tsub_le_iff_right.mpr
  rw [add_comm (ENNReal.ofReal (y:ℝ)),add_assoc]
  exact (tsub_le_iff_right.mp le_rfl).trans (add_le_add le_rfl h)

theorem noExtra (k : K) :
    programShortfall ξ fail p Q x inputs count trial win k ≤
      programLoss ξ fail p Q x inputs count trial win k := by
  unfold programShortfall shortfall
  split
  · exact net_le _ _ _
  · exact bot_le

theorem fundedNet21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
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
    (loss : expectedValue keys (programShortfall ξ fail p Q x inputs count trial win) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have cmp := netCompare ξ fail p Q x (fun k e r H =>
      Dispatch.recordOf (x k e) _ r H (inputs k e r H))
    (fun k j => (count k j).val) (observedWin trial win)
    (netSide ξ fail p Q x inputs count)
    (by
      intro k hs
      unfold netSide retryCredit
      rw [if_pos hs, sub_zero]
      exact le_rfl)
    (by
      intro k hs hu
      unfold netSide retryCredit
      rw [if_neg hs, dif_pos hu, sub_add_cancel]
      exact le_rfl)
    (by
      intro k _
      unfold observedWin
      exact probEvent_le_one)
  exact fundedSlips21 keys fail _ _ _ _ _ _ _ actual lower g prior matchKeys trees
    guide ledger charges checks retained others high highSlip ordinarySlip total highCap ordinaryCap
    low hi (fun k j => Nat.le_of_lt_succ (count k j).isLt) cmp loss top
#print axioms noExtra
#print axioms fundedNet21
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
