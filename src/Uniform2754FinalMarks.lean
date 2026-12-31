import Uniform2754FinalStrong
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
namespace Long
variable {Msg : Type} [DecidableEq Msg] (u : Spec) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample u.game adv q (2^40) w



section
variable {K : Type} [Fintype K] [Fintype Msg] (ν : Law K) (keys : K → Spec)
    (policy : K → Adv Salt Msg Answer)
local notation "G" => (fun k => Spec.game (keys k))
local notation "I" => Space G policy q (2^40) w
local notation "R" => trial ν G policy q (2^40) w
local notation "C" => counts ν G policy q (2^40) w

end
end Long
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
