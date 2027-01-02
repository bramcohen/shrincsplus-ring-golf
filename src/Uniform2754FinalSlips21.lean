import Uniform2754FinalPooled
import Uniform2754ReplayVerified21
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
section
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)

open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
theorem fundedDetailed {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {use : Fin 28 → Bool} {x y deep direct : ℚ}
    (ok : Policy.replayOK use)
    (price : Ledger2754.charge (tableCost (Policy.replayPrice use false)) ≤ direct)
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (a : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide a)
    (retained : tableCost (Ordinary2754.precisePrice a) ≤ x/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    (oc : x+y+123/1000 ≤ 4980) (dc : deep ≤ 2731)
    (pool : 151/138*(x+y+123/1000+deep)+direct ≤ 1945384271/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  obtain ⟨_,fit,paid⟩ := pooledDetailed ok price guide ledger a checks retained others high oc dc pool
  exact underAverage keys fail coin v adv n Q amount gap actual fit paid low hi hn
    (_root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees) c loss top

#print axioms fundedDetailed
end

variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)

open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
theorem funded21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {x y deep : ℚ}
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (a : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide a)
    (retained : tableCost (Ordinary2754.precisePrice a) ≤ x/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    (oc : x+y+123/1000 ≤ 4980) (dc : deep ≤ 2731)
    (pool : 151/138*(x+y+123/1000+deep)+1314555862/10^5 ≤ 1945384271/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact fundedDetailed keys fail coin v adv n Q amount gap actual lower g prior matchKeys trees
    (direct:=1314555862/10^5) Policy.route21 Policy.sevenPrice.1 guide ledger a checks
    retained others high oc dc pool low hi hn c loss top
#print axioms funded21
end

variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)

open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
theorem fundedSlips21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {x y deep : ℚ}
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (a : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide a)
    (retained : tableCost (Ordinary2754.precisePrice a) ≤ x/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    {d1 d2 : ℚ}
    (highSlip : 151/138*deep ≤ 1135+d1)
    (ordinarySlip : 151/138*(x+y+123/1000) ≤ 3738+d2)
    (total : d1+d2 ≤ 143528409/10^5)
    (highCap : 1135+d1 ≤ 151/138*2731)
    (ordinaryCap : 3738+d2 ≤ 151/138*4980)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  refine funded21 keys fail coin v adv n Q amount gap actual lower g prior matchKeys trees
    guide ledger a checks retained others high ?_ ?_ ?_ low hi hn c loss top
  · linarith only [ordinarySlip,ordinaryCap]
  · linarith only [highSlip,highCap]
  · linarith only [highSlip,ordinarySlip,total]
#print axioms fundedSlips21
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
