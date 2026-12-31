import Alias29ExternalPrior
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (keys : K → Key) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
variable {g : Load.Grid B} (x : Load.TableLaw g) {c : Load.Charges} (y : Load.HighLaw c)
variable (bad : K → Prop) (n : ℕ)
open CellChoice.Build
theorem paid (hi : q ≤ 2^127) (hn : n ≤ 2^41) (hm : External.excluded ν bad ≤ 1/2^160)
    {a d : ℚ} (pool : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (reg : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
     :
    External.total ν keys adv q bad n ≤ ENNReal.ofReal ((allowanceAt q+1/2^160+1/2^348:ℚ):ℝ) := by
  have h₀ := allowancePos q
  rw [Rat.cast_add,Rat.cast_add,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (Rat.cast_nonneg.mpr h₀) (by positivity)]
  exact (External.cap ν keys adv q bad n hn).trans
    (add_le_add (add_le_add (allQueries ν keys adv q x y hi pool hd mean reg hc nx ny localPrice)
      (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr hm))) le_rfl)

open Alt131.Bucket
theorem compare (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41) (hm : External.excluded ν bad ≤ 1/2^160)
    {a d : ℚ} (pool : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (reg : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
    {I : Type} [Fintype I] (α : Law I) (obs : I → ℕ) (payoff : I → ℕ → Fin 5 → ℚ)
    (nn : ∀ i u j, 0 ≤ payoff i u j)
    (bridge : (α.ev (fun i => rectangle (payoff i)):ℝ) ≤
      (CellChoice.Build.padded q 0:ℝ) + ((biasFactor*tier:ℚ):ℝ)*(External.total ν keys adv q bad n).toReal) :
    α.ev (fun i => uniform (obs i) (payoff i)) ≤ q*(1/2^127) := by
  have h := paid ν keys adv q x y bad n hi hn hm pool hd mean reg hc nx ny localPrice
  have a0 := allowancePos q
  have b : (External.total ν keys adv q bad n).toReal ≤ ((allowanceAt q+1/2^160+1/2^348:ℚ):ℝ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (by positivity)))
  apply (columnCost α obs payoff nn).trans
  apply le_trans _ (padBound q low)
  apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply (Rat.cast_le (K:=ℝ)).mp
  apply bridge.trans
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left b
    (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ biasFactor*tier)))).trans_eq ?_
  rw [←Rat.cast_mul,←Rat.cast_add]
  congr 1
  unfold CellChoice.Build.padded
  ring
#print axioms External.compare
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004
