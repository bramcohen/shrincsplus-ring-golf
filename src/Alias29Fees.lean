import Alias29SearchCost
import Alt131
import Alias29Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Alias29.SearchCost
open Alt131
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
inductive Shape where
 | tip (r : ℕ)
 | node (b n : ℕ) (left right : Shape)
 deriving DecidableEq
def shape (i : ℕ) : ℕ → ℕ → ℕ → Shape
 | 0,_,_ => .tip (Cycles.nonce i)
 | m+1,d,j =>
   if m=0 ∧ Cycles.deep i ≤ 2*j then .tip (Cycles.nonce i) else
   let b := if m=1 ∧ Cycles.deep i ≤ 4*j then 0 else Cycles.mb i d
   .node b (Cycles.cap i (d-1)) (shape i m (d+1) (2*j)) (shape i m (d+1) (2*j+1))
def layer (i : ℕ) := if i < 3 then i+1 else 0
namespace T0
end T0
namespace T1
end T1
namespace T2
end T2
namespace T3
end T3
namespace T4
end T4
namespace T5
end T5
namespace T6
end T6
namespace T7
end T7
end Alias29.SearchCost
