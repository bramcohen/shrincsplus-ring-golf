import Alias29ExternalClose
import RootFundShort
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
def w : Row := { tightG with cap := 8 }


local notation "U" => sample u.model.game adv q q w
def marked (i : (U).I) (k : ℕ) := Xk event (((U).out i).1.take q) ((U).out i).2.1 k



local notation "C" => tapeCount (2^26) (pass u.m u.t) (dist u.m u.t) u.oth adv q q 8
local notation "M" => PrefixMean.marks (marked u adv q) 8
end
end Short2755.Primary.RootGame.Alias29.External.Sm
