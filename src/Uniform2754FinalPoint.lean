import Uniform2754FinalRow
import Uniform2754FinalLocal
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Input.t (Spec.toInput (u k)))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w

local notation "X" => ordinary u adv q w actualLaw
local notation "Y" => high u adv q w largeLaw
local notation "E" => headers u adv q w
def path (i : I) :=
  let t := (sample (G i.1) (adv i.1) q (2^40) w).out i.2
  t.1 ++ t.2.1

theorem point (i : I) :
    (R).tape.mx i ≤ max Alt131.c (sumAt (Draw2754.liftScore X) i / 2^127) +
      (sumAt (Draw2754.liftScore Y) i + sumAt E i)/2^127 := by
  change price (u i.1).game (path u adv q w i) ≤ _
  rw [fresh]
  have z := sum_le_sum (s:=univ) (fun j _ => splitAt (u i.1) j (path u adv q w i))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib] at z
  have py : 0 ≤ sumAt (Draw2754.liftScore Y) i :=
    sum_nonneg fun j _ => mul_nonneg Draw2754.ratio_pos.le
      (positive (u i.1) largeLaw.score abovePos j (path u adv q w i))
  have pe : 0 ≤ sumAt E i :=
    sum_nonneg fun j _ => positive (u i.1) Draw2754.header
      (fun k n b => mul_nonneg Draw2754.ratio_pos.le (header_nn k n b)) j (path u adv q w i)
  change 2^127 * (∑ j, score (u i.1) (path u adv q w i) j) ≤
    sumAt (Draw2754.liftScore X) i + sumAt (Draw2754.liftScore Y) i + sumAt E i at z
  refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) ?_
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  rw [←add_div,le_div_iff₀ (by positivity),mul_comm,←add_assoc]
  exact z
#print axioms point
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
