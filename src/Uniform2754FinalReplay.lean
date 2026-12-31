import Uniform2754FinalObserved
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
open Distinct
open Wide.Scan2754 (Input event event_mono collect gathered)
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (u : K → Spec) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Input.t (Spec.toInput (u k)))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w


def view (f : K → (c : Place → ℕ) → Body c → Place → ℚ) (j : Place) (i : I) :=
  observed (u i.1).m (u i.1).t (fun c H => f i.1 c H j)
    (u i.1).oth (adv i.1) q (2^40) w.cap i.2

variable {d : Load.Grid B} (a : Load.TableLaw d)
def ordinary := view u adv q w (fun k c H j => a.readAt M k c j (H j))


variable {c : Load.Charges} (b : Load.HighLaw c)
def high := view u adv q w (fun k r H j => b.readAt M k j r H)

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
