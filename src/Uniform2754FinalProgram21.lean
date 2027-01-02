import Uniform2754FinalSlips21
import Uniform2754TransportBottomDriverOuterMeterReduced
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
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
theorem fundedDispatch21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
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
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (bills ξ Q (families Q (portfolio fail p Q x a)) k : ℝ) + raw k)
    (debit : ∀ k, ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (main : ∀ k, strong (fail k) → (portfolio fail p Q x a k).actual (ξ k) ≤ side k)
    (rare : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      (portfolio fail p Q x a k).actual (ξ k) ≤ side k + (law ξ Q k).ev (fun j =>
          1 - (Wide.Scan2754.tries h (values (basisValue p) Q k j).t)^(n k j)))
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have cmp := reduced ξ fail p Q x a n amount gap raw side decomp debit main rare other
  exact fundedSlips21 keys fail _ _ _ n Q amount gap actual lower g prior matchKeys trees
    guide ledger charges checks retained others high highSlip ordinarySlip total highCap ordinaryCap
    low hi hn cmp loss top
#print axioms fundedDispatch21
end

variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (inputs : ∀ k e r H, (x k e).Inputs ((p k e).scene (fail k)).game r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    (count : K → Coin E Q → Fin (2^41+1))
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)

def observedWin (k : K) : ℝ≥0∞ := Pr[win k | trial k]

def programBook := portfolio fail p Q x (fun k e r H =>
  Dispatch.recordOf (x k e) _ r H (inputs k e r H))

def uncovered (k : K) : ℝ≥0∞ :=
  observedWin trial win k - ENNReal.ofReal (bills ξ Q (families Q (programBook fail p Q x inputs)) k : ℝ)

def retryCredit (k : K) : ℚ :=
  if strong (fail k) then 0 else
    if h : usable (fail k) then (law ξ Q k).ev (fun j =>
      1 - (Wide.Scan2754.tries h (values (basisValue p) Q k j).t)^((count k j).val))
    else 0

def netSide (k : K) : ℚ :=
  (programBook fail p Q x inputs k).actual (ξ k) - retryCredit ξ fail p Q count k

def programLoss (k : K) : ℝ≥0∞ :=
  ENNReal.ofReal (netSide ξ fail p Q x inputs count k : ℝ) +
    uncovered ξ fail p Q x inputs trial win k

theorem fundedProgram21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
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
    (loss : expectedValue keys (programLoss ξ fail p Q x inputs count trial win) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys (observedWin trial win)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine fundedDispatch21 ξ fail p Q x (fun k e r H =>
      Dispatch.recordOf (x k e) _ r H (inputs k e r H))
    (fun k j => (count k j).val) (observedWin trial win)
    (programLoss ξ fail p Q x inputs count trial win)
    (uncovered ξ fail p Q x inputs trial win) (netSide ξ fail p Q x inputs count)
    keys actual lower g prior matchKeys trees guide ledger charges checks retained others high
    highSlip ordinarySlip total highCap ordinaryCap low hi ?_ ?_ ?_ ?_ ?_ ?_ loss top
  · exact fun k j => Nat.le_of_lt_succ (count k j).isLt
  · intro k
    unfold uncovered
    rw [add_comm]
    exact tsub_le_iff_right.mp le_rfl
  · exact fun _ => le_rfl
  · intro k hs
    unfold netSide retryCredit
    rw [if_pos hs, sub_zero]
    exact le_rfl
  · intro k hs hu
    unfold netSide retryCredit
    rw [if_neg hs, dif_pos hu, sub_add_cancel]
    exact le_rfl
  · intro k _
    unfold observedWin
    exact probEvent_le_one
#print axioms fundedProgram21
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
