import Alias29ContactsPairRankLite
import Lean.Elab.Term
import Lean.Meta.AppBuilder
namespace RadiusMini.Bias
set_option maxHeartbeats 150000000
set_option maxRecDepth 31000
set_option exponentiation.threshold 300000
open Alias29.FastRows Alias29.PairLite
structure Factors where
 w : Int
 centered : Nat
 early : Nat
 late : Nat
 deriving Inhabited
end RadiusMini.Bias
