import Alias29AdjustedTree
import Lean
namespace Alias29.Integer
namespace Suggest
open Lean Elab Term
instance : Inhabited Tree := ⟨.leaf 0 0⟩
structure Item where
 a : Nat
 c : Nat
 g : Nat
 extra : Nat
 m : Nat
 deriving Inhabited
end Suggest
def fetch : List Tree → Nat → Tree
 | [],_ => .leaf 0 0
 | h::_,0 => h
 | _::t,k+1 => fetch t k
end Alias29.Integer
