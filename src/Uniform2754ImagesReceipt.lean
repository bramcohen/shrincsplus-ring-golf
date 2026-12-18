import Uniform2754ImagesSaved
import Uniform2754ImagesBilled
namespace Uniform2754.Calls.Wire.Opening
open Alias29.U2754.Images.Format (Sig)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
variable (w : Width) (p : Place) (x : Bases) (h : Draw) (o : Fin 64)
theorem receipt (q : Sig) (r : Request) (b : o.val < w.owners)
    (e : billedFail w p x r h = false) (k : Fin (rootCount w))
    (u v : Bool) (i j : Fin 8) :
    let z := chosen (h ∘ physical) (widen p) o w (x o).1 (x o).2 k u v i j
    let f := chosenFits (h ∘ physical) (widen p) o w (x o).1 (x o).2 k u v i j
    verifyTwo (h ∘ physical) (widen p) o u v (pick v (pick u (x o))) i j
      (Alias29.U2754.Images.Format.emit (install q z f)) = some (entry w p x h o k) := by
  have g := ready w p x h o r b e
  exact roundtrip (h ∘ physical) (widen p) o q w (x o).1 (x o).2 k u v i j g.1 g.2
#print axioms receipt
end
end Uniform2754.Calls.Wire.Opening
