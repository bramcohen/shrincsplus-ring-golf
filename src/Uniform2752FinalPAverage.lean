import Uniform2752FinalPMeanCap
import Uniform2754FinalAverage

/-! Statement and proofs; built by the lead before landing.

Parametric twins of `newAlgebra`, `finishMean` and `scaledMean` of `Uniform2754FinalAverage`. The raw scan stays on the
old key; only the cap step mentions the point `P`. The mean statements are generalised in a scale `S` (`finishMeanS`,
`scaledMeanS`) with the cap inequality as the hypothesis `hS`; `finishMeanP`, `scaledMeanP` instantiate `S := scaled P`
through `tighterMeanCapP`. The reserve is exactly `1/10^6` and the high charge is fixed to `3200`.

The scan point `P` and the upper end `H` of the scan interval (`InScanH H P`) are PARAMETERS; the `K = 5713` instance is
the corollaries `finishMeanP_5713` and `scaledMeanP_5713` in this file.
Named hypothesis: `MeanCapEnds H` (the row-table endpoint check at `H`, from `Uniform2752FinalPMeanCap`, proved there for
`H = 5713` as `meanCapEnds_5713`). Literals that are not functions of `K`: `40000`, `3200`, `380688`, `10^6`, `2/10^16`,
`2^40`. Joint satisfiability: `MeanCapEnds 5713` is proved, so the hypotheses are inhabited at `H = 5713`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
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

theorem newAlgebraP {r x y f : ℚ}
    (hx : x ≤ r*40000/10^6)
    (hy : y ≤ r*r*3200/10^6/2^127+f) :
    x/2^127 + reserve/2^127 + y ≤ (r*40000/10^6 + 1/10^6)/2^127 + (r*r*3200/10^6/2^127+f) := by
  unfold reserve
  linarith only [hx,hy]

theorem finishMeanS (S : ℚ) {r : ℚ} (h : (w,r) ∈ AllRows.rows) (hw : w ∈ tightTable)
    (hS : (r*40000/10^6 + 1/10^6)/2^127 + (r*r*3200/10^6/2^127 + Cap.F w) ≤
      (Alt131.acc/2)*(1/2/S))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ)
    (point : ∀ i, unmax keys adv q w i ≤ sumAt (ordinary U adv q w localLaw) i/2^127
      + reserve/2^127 + other i)
    (c : Load.Charges) (hc : c.pooledCost + 2/10^16 ≤ 3200/10^6)
    (big : Load.HighLaw c)
    (excess : (R).tape.ev other ≤ (R).tape.ev (sumAt (high U adv q w big))/2^127 + Cap.F w) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/S := by
  have marg := localLaw.marginal w ν M (R).tape.toLaw _ (ordinary_replay ν U adv q w localLaw)
  let mix := g.mixture w ν M (R).tape.toLaw _ hw marg
  have hm : mix.mean ≤ r*40000/10^6 := by
    rw [mul_div_assoc]
    exact (g.rescale w r h Load.linearFee Load.linearNN).trans
      (mul_le_mul_of_nonneg_left mean (zero_le_one.trans (schedule w r h).1))
  have y := Load.bundled c w r h hw ν M _ 3200 hc
    (big.bill w ν M T (R).tape.toLaw _ (high_replay ν U adv q w big) other excess)
  have e := RootGame.mono (R).tape.toLaw point
  rw [RootGame.add,RootGame.add,RootGame.div,RootGame.const] at e
  apply le_of_mul_le_mul_left _ (show 0 < Alt131.acc/2 by decide +kernel)
  exact (compare_mean ν keys adv q w).trans (e.trans
    ((newAlgebraP (mix.ordinaryMean.trans hm) y).trans hS))

theorem finishMeanP {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows) (hw : w ∈ tightTable)
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ)
    (point : ∀ i, unmax keys adv q w i ≤ sumAt (ordinary U adv q w localLaw) i/2^127
      + reserve/2^127 + other i)
    (c : Load.Charges) (hc : c.pooledCost + 2/10^16 ≤ 3200/10^6)
    (big : Load.HighLaw c)
    (excess : (R).tape.ev other ≤ (R).tape.ev (sumAt (high U adv q w big))/2^127 + Cap.F w) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/Final2754P.scaled P :=
  finishMeanS ν keys adv q w (Final2754P.scaled P) h hw (tighterMeanCapP hE P hK w r h)
    g localLaw mean other point c hc big excess

/-- The `K = 5713` instance. -/
theorem finishMeanP_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows) (hw : w ∈ tightTable)
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ)
    (point : ∀ i, unmax keys adv q w i ≤ sumAt (ordinary U adv q w localLaw) i/2^127
      + reserve/2^127 + other i)
    (c : Load.Charges) (hc : c.pooledCost + 2/10^16 ≤ 3200/10^6)
    (big : Load.HighLaw c)
    (excess : (R).tape.ev other ≤ (R).tape.ev (sumAt (high U adv q w big))/2^127 + Cap.F w) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/Final2754P.scaled P :=
  finishMeanP ν keys adv q w meanCapEnds_5713 P hK h hw g localLaw mean other point c hc big excess

variable {g : Load.Grid B} (x : Load.TableLaw g) {c : Load.Charges} (y : Load.HighLaw c)
local notation "X" => ordinary U adv q w x
local notation "Y" => high U adv q w y
local notation "E" => forecast keys adv q w header

include adv in
theorem scaledMeanS (S : ℚ) {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi)
    (hS : (r*40000/10^6 + 1/10^6)/2^127 + (r*r*3200/10^6/2^127 + Cap.F w) ≤
      (Alt131.acc/2)*(1/2/S))
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ 3200/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
    (hh : HeaderBound) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/S := by
  refine finishMeanS ν keys adv q w S h hw hS g x mean (excess keys adv q w y) ?_ c hc y ?_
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

include adv in
theorem scaledMeanP {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ 3200/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
    (hh : HeaderBound) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/Final2754P.scaled P :=
  scaledMeanS ν keys adv q w x y (Final2754P.scaled P) h low edge hw hi
    (tighterMeanCapP hE P hK w r h) mean hc nx ny localPrice hh

include adv in
/-- The `K = 5713` instance. -/
theorem scaledMeanP_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ 3200/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
    (hh : HeaderBound) :
    ν.ev (fun k => average (keys k) (2^40+w.cap)) ≤ 1/2/Final2754P.scaled P :=
  scaledMeanP ν keys adv q w x y meanCapEnds_5713 P hK h low edge hw hi mean hc nx ny localPrice hh

#print axioms finishMeanP
#print axioms scaledMeanP
#print axioms finishMeanP_5713
#print axioms scaledMeanP_5713
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
