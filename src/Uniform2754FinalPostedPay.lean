import Alias29ColumnStopped
import Uniform2754FinalUsable
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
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
variable {f : Failures} (h : usable f) (a : SetData) {Msg : Type} [DecidableEq Msg] (u : Input) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game a u) adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit
local notation "C" => tapeCount (2^26) (pass a u.t) (dist a u.t) u.oth adv q (2^40) w.cap

open Final2754

variable [Fintype Msg]

section
variable (n : ℕ)
def postedCharge := Stopped.posted (game (data h) u) adv q +
      ENNReal.ofReal ((1-(tries h u.t)^n : ℚ):ℝ)

end
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
