import Alias29ExternalCache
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
variable {g : Load.Grid B} (x : Load.TableLaw g) {c : Load.Charges} (y : Load.HighLaw c)
variable (bad : K → Prop) (n : ℕ)
def excluded := ν.ev fun i => if bad i then 1 else 0
def total := ∑ i, ENNReal.ofReal (ν.wt i:ℝ) *
   (if bad i then 1 else
    (Pr[detBad (G i).covered | detGame (config (G i)) (adv i) q (2^40)] +
       ENNReal.ofReal ((1-(Search.tries (keys i))^n:ℚ):ℝ)))
theorem cap (hn : n ≤ 2^41) :
    total ν keys adv q bad n ≤
      risk ν G adv q (2^40) + ENNReal.ofReal ((excluded ν bad:ℚ):ℝ) + ENNReal.ofReal ((1/2^348:ℚ):ℝ) := by
  have e (f : K → ℚ) (hf : ∀ i, 0 ≤ f i) :
      ENNReal.ofReal (ν.ev f:ℝ) = ∑ i, ENNReal.ofReal (ν.wt i:ℝ)*ENNReal.ofReal (f i:ℝ) := by
    rw [Law.ev,Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => Rat.cast_nonneg.mpr (mul_nonneg (ν.pos i) (hf i)))]
    exact sum_congr rfl fun i _ => by rw [Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (ν.pos i))]
  have c : ENNReal.ofReal ((1/2^348:ℚ):ℝ) =
      ∑ i, ENNReal.ofReal (ν.wt i:ℝ)*ENNReal.ofReal ((1/2^348:ℚ):ℝ) := by
    have t := e (fun _ => 1/2^348) (fun _ => by positivity)
    rw [RootGame.const] at t
    exact t
  rw [risk,excluded,e _ (fun i => by split <;> norm_num),c,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_add,←mul_add]
  refine mul_le_mul' le_rfl ?_
  by_cases b : bad i
  · simp only [if_pos b,Rat.cast_one,ENNReal.ofReal_one]
    exact le_add_right (le_add_left le_rfl)
  · rw [if_neg b,if_neg b,Rat.cast_zero,ENNReal.ofReal_zero,add_zero]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      ((Rat.cast_le (K:=ℝ)).mpr (Search.retries _ n hn)))
#print axioms cap
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004
