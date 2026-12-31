import Lean.Elab.Term
import Lean.Meta.AppBuilder
namespace RadiusMini.Propose
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000
structure Op where
 step : Nat
 code : Nat
 cost : Nat → Nat
 deriving Inhabited
end RadiusMini.Propose
