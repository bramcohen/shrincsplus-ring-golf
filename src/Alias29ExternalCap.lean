import Alias29ExternalSmall
namespace Short2755.Primary.RootGame.Alias29.External.Sm
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {Msg : Type} [DecidableEq Msg] (u : Key) (adv : Adv Salt Msg Answer) (q L : ℕ)
local notation "U" => sample u.model.game adv q q w


variable {K : Type} [Fintype K] [Fintype Msg] (ν : Law K) (keys : K → Key) (policy : K → Adv Salt Msg Answer)
local notation "G" => (fun k => Model.game (Key.model (keys k)))
def avg (n : ℕ) := ν.ev (fun k => average (keys k) n)
end
end Short2755.Primary.RootGame.Alias29.External.Sm
