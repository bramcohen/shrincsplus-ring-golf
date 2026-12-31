import Uniform2754TransportJoint
namespace Uniform2754.Menu.Transport.Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option exponentiation.threshold 550
abbrev Coins (I : Type) := I × Label → Answer
variable {I C : Type} (k : I → C) (inj : Function.Injective k)
 (T : C → Answer) (d : Coins I)
include inj in
include inj
end
end Uniform2754.Menu.Transport.Fiber
