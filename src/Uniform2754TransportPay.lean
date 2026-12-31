import Uniform2754TransportTable
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 550
def truncate (v : Label) : Label :=
 (⟨v.1.val % 2^120,by omega⟩,v.2)
variable {I D S : Type}
def output (hidden : Read I → Bool) (r : Read I) (v : Label) : Option Label :=
 if hidden r then none else
 match r with
 | .owner .. => some (truncate v)
 | _ => some v
def evalTag (x : D → Label) : Label ⊕ D → Label
 | .inl v => v
 | .inr i => x i
namespace Prefix
variable (t : Prefix D I S)
variable [Fintype D] [DecidableEq D]
end Prefix
end
end Uniform2754.Menu.Transport
