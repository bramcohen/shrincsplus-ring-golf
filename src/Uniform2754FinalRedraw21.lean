import Uniform2754FinalDraw21
namespace Short2755.Primary.RootGame.Counter92
open Finset OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {A B C : Type} [Fintype A] [DecidableEq B] (f : A → B)
theorem matched (u : ↥(univ.image f)) :
  (univ.filter fun x => f x = u.val).Nonempty := by
 obtain ⟨x,hx,e⟩ := mem_image.mp u.property
 exact ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
def redraw (h : (univ.image f).Nonempty) (next : A → ProbComp C) :=
 selectOn (univ.image f) h >>= fun u =>
  selectOn _ (matched f u) >>= fun x => next x.val
end
end Short2755.Primary.RootGame.Counter92
