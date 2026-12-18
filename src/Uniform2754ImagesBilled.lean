import Uniform2754ImagesAllGood
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
variable (w : Width) (p : Place) (x : Bases) (h : Draw) (o : Fin 64)
def entry (k : Fin (rootCount w)) :=
  ((raw p w o (x o).1 (x o).2).get h).2 k
theorem ready (r : Request) (b : o.val < w.owners) (e : billedFail w p x r h = false) :
    valid (menu (h ∘ physical) w (widen p) (sub o 0) (x o).1) ∧
    valid (menu (h ∘ physical) w (widen p) (sub o 1) (x o).2) := by
  have ne : ¬exception w p x h := fun t => by simp [billedFail,t] at e
  exact applies w p x h o b ne
#print axioms ready
end
end Uniform2754.Calls.Wire.Opening
