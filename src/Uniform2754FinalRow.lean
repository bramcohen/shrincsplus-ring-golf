import Uniform2754FinalReplay
import Uniform2754FinalMarks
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

def headers := view u adv q w (fun k c H j => Draw2754.readHeader (M k) j c H)
theorem headers_ev (j : Place) : (R).tape.ev (headers u adv q w j) ≤ ν.ev fun k =>
    batch (Draw2754.conditionalDraw (M k) (T k)) (Draw2754.readHeader (M k) j)
      (2^40+w.cap) (fun _ => 0) default := by
  rw [trial_ev]
  apply RootGame.mono
  intro k
  exact (all_collected (u k).m (u k).t (Draw2754.readHeader (M k) j) (u k).oth
    (adv k) q (2^40) w.cap).le

theorem early {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    (R).tape.ev (terminalCost (R).count.n w (R).earlyScore) ≤ q*PrefixMean.fee w := by
  have L := Ledger2754.unscaled fit ok
  exact Long.early_bound q w ν u adv hw low edge hi
    (withMean ν (fun k => (u k).key) adv q w actualLaw largeLaw h low edge hw hi
      L.pool L.hd L.mean L.reg L.hc L.nx L.ny L.localPrice headerOK).1
#print axioms headers_ev
#print axioms early
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
