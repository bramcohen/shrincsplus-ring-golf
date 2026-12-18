import Alias29ExternalReplay
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (u : K → Model) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Model.game (u k))
local notation "M" => (fun k => Model.m (u k))
local notation "T" => (fun k => Model.t (u k))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open _root_.Short2755.Primary.Grid.Join.Measure

theorem complete {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable)
    {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (nn : ∀ j i, 0 ≤ ordinary u adv q w localLaw j i)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (point : ∀ i, (R).tape.mx i ≤ max Alt131.c ((∑ j, ordinary u adv q w localLaw j i)/2^127)
      + z/2^127 + other i)
    (regular : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (c : Load.Charges) (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (big : Load.HighLaw c)
    (excess : (R).tape.ev other ≤ (R).tape.ev (sumAt (high u adv q w big))/2^127 + Cap.F w)
    (he : (R).tape.ev (terminalCost (R).count.n w (R).earlyScore) ≤ q*PrefixMean.fee w) :
    ∃ p : ℚ, risk ν G adv q (2^40) ≤ ENNReal.ofReal (p:ℝ) ∧
      CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  exact ⟨bill ν G adv q (2^40) w, risk_le ν G adv q (2^40) w,
    fromDraws (R) h low edge _ total hd nn ν M g localLaw T
      (ordinary_replay ν u adv q w localLaw) hw mean other z reserve hz point regular c hc big _
      (high_replay ν u adv q w big) excess he _ (pay_trial ν G adv q (2^40) w)⟩
#print axioms complete
end
end Short2755.Primary.RootGame.Alias29.External
