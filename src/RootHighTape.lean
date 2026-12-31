import RootEarlyBatch
import RootEarlyBind
import RootCountSingle
import RootFitsModel
import RootFitsLayout
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv sampleList sampleList_append ev_congr_S)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
variable {D J : Type} [Fintype J] [DecidableEq J]
    (ρ : Law J) (dist : ProbComp D) (read : D → J × Choice) (j : J)

def gather : List D → List Choice → List Choice
  | [],H => H
  | d::ds,H => gather ds (if (read d).1 = j then (read d).2::H else H)


variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (T : ℕ) (acc oth : ProbComp Bool) (adv : Adv Salt Msg D) (q l m : ℕ)
local notation "R" => tapeSample T acc dist oth adv q l m
def atPosition (i : (R).I) :=
  gather read j (((R).out i).1 ++ ((R).out i).2.1) []

end
end Short2755.Primary.RootGame.Counter92
