import Alias29ExternalRaw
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
    (ν : Law K) (keys : K → Key) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => (fun k => Key.model (keys k))
local notation "G" => (fun k => Model.game (U k))
local notation "M" => (fun k => Model.m (U k))
local notation "T" => (fun k => Model.t (U k))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open _root_.Short2755.Primary.Grid.Join.Measure
def unmax (i : I) := mass (keys i.1) (adv i.1) q w i.2

theorem compare_mean :
    Alt131.acc/2 * ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤
      (R).tape.ev (unmax keys adv q w) := by
  rw [trial_ev,←RootGame.mul]
  exact RootGame.mono ν fun k => mass_mean (keys k) (adv k) q w

private theorem algebra {r a d z x y f : ℚ} (hr : 1 ≤ r) (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (hx : x ≤ r*40000/10^6) (hz : z ≤ r*a/10^6)
    (hy : y ≤ r*r*d/10^6/2^127+f) :
    x/2^127 + z/2^127 + y ≤ (r*40000/10^6+ceiling r)/2^127+f := by
  linarith only [hx,hz,hy,poolCost hr total hd]

theorem finish {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi)
    {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (nn : ∀ j i, 0 ≤ ordinary U adv q w localLaw j i)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (nnz : ∀ i, 0 ≤ z/2^127 + other i)
    (point : ∀ i, unmax keys adv q w i ≤ sumAt (ordinary U adv q w localLaw) i/2^127
      + z/2^127 + other i)
    (regular : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (c : Load.Charges) (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (big : Load.HighLaw c)
    (excess : (R).tape.ev other ≤ (R).tape.ev (sumAt (high U adv q w big))/2^127 + Cap.F w) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/scale ∧
    ∃ p : ℚ, risk ν G adv q (2^40) ≤ ENNReal.ofReal (p:ℝ) ∧
      CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  have limit : ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/scale := by
    have marg := localLaw.marginal w ν M (R).tape.toLaw _ (ordinary_replay ν U adv q w localLaw)
    let mix := g.mixture w ν M (R).tape.toLaw _ hw marg
    obtain ⟨hm,hz'⟩ := g.limits w r h ν M (R).tape.toLaw _ hw marg hz mean regular
    have p : 0 ≤ mix.forecast := sum_nonneg fun i _ => mul_nonneg (mix.pos i) (Load.directNN _)
    have zlim : z ≤ r*a/10^6 := (le_add_of_nonneg_left p).trans hz'
    have y := Load.bundled c w r h hw ν M _ d hc
      (big.bill w ν M T (R).tape.toLaw _ (high_replay ν U adv q w big) other excess)
    have e := RootGame.mono (R).tape.toLaw point
    rw [RootGame.add,RootGame.add,RootGame.div,RootGame.const] at e
    apply le_of_mul_le_mul_left _ (show 0 < Alt131.acc/2 by decide +kernel)
    exact (compare_mean ν keys adv q w).trans (e.trans
      ((algebra (schedule w r h).1 total hd (mix.ordinaryMean.trans hm) zlim y).trans
        (allowance w r h)))
  refine ⟨limit,?_⟩
  refine complete ν U adv q w h low edge hw total hd g localLaw nn mean other z reserve hz ?_
    regular c hc big excess (early_bound q w ν keys adv hw low edge hi limit)
  · intro i
    change price (Key.model (keys i.1)).game (history (keys i.1) (adv i.1) q w i.2) ≤ _
    rw [fresh]
    apply max_le
    · rw [add_assoc]
      exact le_add_of_le_of_nonneg (le_max_left _ _) (nnz i)
    · exact (point i).trans (add_le_add_left (add_le_add_left (le_max_right ..) _) _)
#print axioms finish
end
end Short2755.Primary.RootGame.Alias29.External
