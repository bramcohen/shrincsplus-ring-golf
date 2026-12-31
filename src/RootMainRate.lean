import RootEarlyExperiment
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1)
variable {G Msg D : Type} (covered : List D → D → Prop) (C : List D)
def seenMain (s : St G Msg D) := s.core.otherBad = true ∨
 ∃ j ∈ s.core.tag3, covered C j.2.2
end
end Short2755.Primary.RootGame.Counter92
