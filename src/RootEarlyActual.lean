import RootEarlySample
import RootEarlyMix
namespace Short2755.Primary.RootGame.Counter92
open Windows Coverage Credit RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {Msg D : Type} [Fintype Msg] [DecidableEq Msg]
    (T : ℕ) (acc : ProbComp Bool) (dist : ProbComp D) (oth : ProbComp Bool)
    (adv : Adv Salt Msg D) (q l : ℕ)

/-- The full adaptive computation, with no identification hypothesis. -/
def actual : Sample (detGame (params T acc dist oth) adv q l) :=
  Classical.choice (represented _)

local notation "r" => actual T acc dist oth adv q l




variable {I : Type} [Fintype I] (μ : Law I)


end
end Short2755.Primary.RootGame.Counter92
