import Uniform2754FinalMean
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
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
private theorem newAlgebra {r a d z x y f : ℚ} (hr : 1 ≤ r) (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (hx : x ≤ r*40000/10^6) (hz : z ≤ r*a/10^6)
    (hy : y ≤ r*r*d/10^6/2^127+f) :
    x/2^127 + z/2^127 + y ≤ (r*40000/10^6+ceiling r)/2^127+f := by
  linarith only [hx,hz,hy,poolCost hr total hd]

theorem finishMean {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (_low : 380688 ≤ q) (_edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (_hi : q ≤ w.hi)
    {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (_nn : ∀ j i, 0 ≤ ordinary U adv q w localLaw j i)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (_nnz : ∀ i, 0 ≤ z/2^127 + other i)
    (point : ∀ i, unmax keys adv q w i ≤ sumAt (ordinary U adv q w localLaw) i/2^127
      + z/2^127 + other i)
    (regular : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (c : Load.Charges) (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (big : Load.HighLaw c)
    (excess : (R).tape.ev other ≤ (R).tape.ev (sumAt (high U adv q w big))/2^127 + Cap.F w) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/Final2754.scaled := by
  have limit : ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/Final2754.scaled := by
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
      ((newAlgebra (schedule w r h).1 total hd (mix.ordinaryMean.trans hm) zlim y).trans
        (tighterMeanCap w r h)))
  exact limit
variable {g : Load.Grid B} (x : Load.TableLaw g) {c : Load.Charges} (y : Load.HighLaw c)
local notation "X" => ordinary U adv q w x
local notation "Y" => high U adv q w y
local notation "E" => forecast keys adv q w header
include adv in
theorem scaledMean {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi)
    {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (reg : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
    (hh : HeaderBound) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/Final2754.scaled := by
  refine finishMean ν keys adv q w h low edge hw hi total hd g x
    (forecast_nn keys adv q w x.score nx) mean (excess keys adv q w y) reserve reserve
    (le_mul_of_one_le_left (by decide +kernel) (schedule w r h).1) ?_ ?_ reg c hc y ?_
  · intro i
    have py : 0 ≤ sumAt Y i := sum_nonneg (fun j _ => forecast_nn keys adv q w y.score ny j i)
    have pe : 0 ≤ sumAt E i := sum_nonneg (fun j _ => forecast_nn keys adv q w header header_nn j i)
    unfold excess
    linarith only [py,pe]
  · intro i
    have z := sum_le_sum (s:=univ) (fun j _ => local_le (keys i.1) x.score y.score localPrice j
      (history (keys i.1) (adv i.1) q w i.2))
    rw [←mul_sum,sum_add_distrib,sum_add_distrib] at z
    change 2^127 * unmax keys adv q w i ≤ sumAt X i + sumAt Y i + sumAt E i at z
    unfold excess
    linarith only [z]
  · have e := header_forecast ν keys adv q w hw hh
    change (R).tape.ev (sumAt E) ≤ reserve at e
    unfold excess
    rw [RootGame.div,RootGame.sub,RootGame.add,RootGame.const]
    linarith only [e,fire_nonneg w hw]
#print axioms scaledMean
end
end Short2755.Primary.RootGame.Alias29.External
