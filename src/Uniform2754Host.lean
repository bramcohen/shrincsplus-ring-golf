import Uniform2754Flags
import Alias29AdjustedTree
import Lean
namespace Alias29.Integer.Recover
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
end Alias29.Integer.Recover
