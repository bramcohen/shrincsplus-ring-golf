import RootEarlyDraw
namespace Short2755.Primary.RootGame.Counter92
open Finset ShrincsGolfCandidate.CodeW OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000
def selectOn {A : Type} (s : Finset A) (h : s.Nonempty) : ProbComp ↥s :=
 letI : Nonempty ↥s := by obtain ⟨x,hx⟩ := h; exact ⟨⟨x,hx⟩⟩
 uniform ↥s
end
end Short2755.Primary.RootGame.Counter92
