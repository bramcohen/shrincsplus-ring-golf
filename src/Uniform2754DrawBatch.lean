import Uniform2754DrawLaw
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
variable (m : Mask (Fin 512)) (t : Carry)
open Batch Distinct



variable (g : (c : Place → ℕ) → Body c → ℚ) (hg : ∀ c H, 0 ≤ g c H)
local notation "B" => batch (conditionalDraw m t)


variable {Msg : Type} [DecidableEq Msg] (oth : ProbComp Bool)
    (adv : Adv Salt Msg Answer) (q l r : ℕ)
local notation "R" => tapeSample (2^26) (pass m t) (dist m t) oth adv q l r



end
end Short2755.Primary.RootGame.Alias29.Draw2754
