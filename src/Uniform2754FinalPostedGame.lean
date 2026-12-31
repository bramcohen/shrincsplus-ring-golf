import Uniform2754FinalRoutes
import Uniform2754FinalUsable
import Alias29ColumnStopped
import Uniform2754FinalPostedLong
import Uniform2754FinalPostedPay
import Uniform2754FinalPostedCap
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
open Final2754
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (u : Spec) (adv : Adv Salt Msg Answer) (q : ℕ)
def postedChanceAt :=
  Stopped.posted u.game adv q

theorem postedFixed {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
    (lo : 1 ≤ q) (hi : q ≤ 2^127) :
    postedChanceAt u adv q ≤ ENNReal.ofReal (allowanceAt q:ℝ) := by
  by_cases large : 380688 ≤ q
  · have t := postedLongGame oneKey (fun _ => u) (fun _ => adv) q fit ok large hi
    unfold Stopped.splitRisk at t
    rw [Fintype.sum_unique,show oneKey.wt default = 1 from rfl,Rat.cast_one,ENNReal.ofReal_one,one_mul] at t
    exact t
  · have m := short_price oneKey (fun _ => u.key) q lo (by omega)
      (short_mean fit ok oneKey (fun _ => u.key))
    unfold Sm.avg at m
    rw [RootGame.const] at m
    exact (postedShortGame u adv q (by omega)).trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr m))

def postedMasked (v : Input) (f : Failures) (h : strong f) : Spec :=
  ⟨v,⟨f.leaf,f.branch,f.suffix,f.top,h.1,h.2.1,h.2.2.1,Nat.eq_zero_of_le_zero h.2.2.2,
    Fintype.card_fin _⟩⟩

def postedTotal (v : Input) (policy : Adv Salt Msg Answer) (l n : ℕ) (f : Failures) :=
  if h : strong f then postedChanceAt (postedMasked v f h) policy l
  else if w : usable f then Wide.Scan2754.postedCharge w v policy l n else 1
#print axioms postedFixed
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
