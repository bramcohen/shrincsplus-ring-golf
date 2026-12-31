import Uniform2754FinalSmall
import Alias29ColumnStopped
import Uniform2754FinalPoint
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
variable {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
include fit ok in
theorem postedBoundRow {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Stopped.splitRisk ν G adv q ≤ ENNReal.ofReal (allowanceAt q:ℝ) := by
  let box : Draw2754.Window I K q (Stopped.splitBill ν G adv q (2^40) w) :=
    ⟨R,w,r,h,edge,X,
      fun j i => positive (u i.1) actualLaw.score lowPos j (path u adv q w i),
      ν,M,T,ordinary_replay ν u adv q w actualLaw,
      Y,high_replay ν u adv q w largeLaw,
      E,headers_ev ν u adv q w,point ν u adv q w,
      early ν u adv q w fit ok h low edge hw hi,Stopped.split_trial ν G adv q (2^40) w⟩
  exact (Stopped.split_le ν G adv q (2^40) w (.inl rfl)).trans
    (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (box.bound low fit ok)))

include fit ok in
theorem postedLongGame (large : 380688 ≤ q) (hi : q ≤ 2^127) :
    Stopped.splitRisk ν G adv q ≤ ENNReal.ofReal (allowanceAt q:ℝ) := by
  obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ q ∨ z = tightG) ∧ q ≤ z.hi := by
    by_cases short : q ≤ tightG.hi
    · exact ⟨tightG,by simp [tightTable],.inr rfl,short⟩
    obtain ⟨z,hz,l,h⟩ := tightCovered q
      ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge short).le) hi
    exact ⟨z,hz,.inl l,h⟩
  obtain ⟨r,hr⟩ := AllRows.coverage z hz
  exact postedBoundRow ν u adv q z fit ok hr large l hz h
#print axioms postedLongGame
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
