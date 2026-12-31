import Alias29ContactsPairRankLite
namespace RadiusMini.Fee
set_option maxHeartbeats 100000000
set_option maxRecDepth 31000
set_option exponentiation.threshold 300000
def pick (i : Fin 4) := decide (i=0)
def unpeel (R z : Nat) : Nat → Nat
 | 0 => z % R
 | n+1 => unpeel R (z/R) n
def a := 75187001146672229008608031147086504243851490652149765768765440
def b := 5338917506952318531738535634985393218698453593017085591576576
end RadiusMini.Fee
