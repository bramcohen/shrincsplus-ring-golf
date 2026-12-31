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

variable (m : Mask (Fin 512)) (t : Carry)
variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (Draw2754.conditionalDraw m t)
variable {Msg : Type} [DecidableEq Msg] (oth : ProbComp Bool)
    (adv : Adv Salt Msg Answer) (q l r : ℕ)
local notation "R" => tapeSample (2^26) (Draw2754.pass m t) (Draw2754.dist m t) oth adv q l r
def observed (i : (R).I) := Wide.Scan2754.collect g (((R).out i).1 ++ ((R).out i).2.1) (fun _ => 0) default



end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
