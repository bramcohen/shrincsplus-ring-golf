import Uniform2754ChainRadiusProofJointCache22
import Uniform2754ChainRadiusProofJointScale22
namespace RadiusMini.Trial
open WarmMini RadiusMini.Card
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000
def plain (m : Fin 16) (e : Nat) :=
 fold22 14 (2^928) (decide (12<e)) (slots22 m) e
def lookup : Fin 16 → Nat → Nat
 | 0 => bill0
 | 1 => bill1
 | 2 => bill2
 | 3 => bill3
 | 4 => plain 4
 | 5 => bill5
 | 6 => bill6
 | 7 => bill7
 | 8 => plain 8
 | 9 => bill9
 | 10 => bill10
 | 11 => bill11
 | 12 => bill12
 | 13 => bill13
 | 14 => bill14
 | 15 => bill15
 | ⟨k+16,h⟩ => by omega
def stored (m : Fin 16) (e : Nat) : Nat :=
 if e < 15 then lookup m e else plain m e
end RadiusMini.Trial
