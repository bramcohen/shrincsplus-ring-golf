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
theorem fixedRow {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Stopped.splitBill ν G adv q (2^40) w ≤ allowanceAt q := by
  let box : Draw2754.Window I K q (Stopped.splitBill ν G adv q (2^40) w) :=
    ⟨R,w,r,h,edge,X,
      fun j i => positive (u i.1) actualLaw.score lowPos j (path u adv q w i),
      ν,M,T,ordinary_replay ν u adv q w actualLaw,
      Y,high_replay ν u adv q w largeLaw,
      E,headers_ev ν u adv q w,point ν u adv q w,
      early ν u adv q w fit ok h low edge hw hi,Stopped.split_trial ν G adv q (2^40) w⟩
  exact box.bound low fit ok

include fit ok in
theorem singleRow {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi)
    (v : Spec) (a : Adv Salt Msg Answer) :
    (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w) ≤ allowanceAt q := by
  have t := fixedRow oneKey (fun _ => v) (fun _ => a) q w fit ok h low edge hw hi
  rw [Stopped.splitBill,law,jointLaw.ev] at t
  change oneKey.ev (fun _ => (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w)) ≤ allowanceAt q at t
  rw [RootGame.const] at t
  exact t
#print axioms singleRow
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
