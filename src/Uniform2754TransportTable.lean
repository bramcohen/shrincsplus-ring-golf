import Uniform2754TransportReduced
namespace Uniform2754.Menu.Transport
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 550
variable {I K S : Type} [DecidableEq K]
abbrev Cell := Fin (2^512)
namespace Prefix
variable {D : Type} (t : Prefix D I S)
def cell (x : D → Menu.Label) (r : Read I) : Cell :=
 ⟨t.keys x r, by cases r <;> first | exact Wire.Ring.bound _ | exact Wire.Root.bound _⟩
end Prefix
end
end Uniform2754.Menu.Transport
