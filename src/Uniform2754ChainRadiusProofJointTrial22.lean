import Uniform2754ChainRadiusProofJointBase22
import Uniform2754ChainRadiusProofJointFold22
import Uniform2754ChainWarmProofMiniLate
import Uniform2754ChainRadiusProofJointSpecial22
import Uniform2754ChainRadiusProofJointMini
import Uniform2754ChainWarmProofTraceBooks
namespace RadiusMini.Trial
open WarmMini WarmMini.Tail RadiusMini.Card
set_option maxHeartbeats 32000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000
def add (n : Nat) (f : Nat → Nat) := ((List.range (n+1)).map f).sum
def mulDown (n : Nat) : Nat → Nat
 | 0 => 1
 | a+1 => (n-a)*mulDown n a
def sleep (u : Nat) : Nat → Nat → Nat → Nat
 | 0,_,j => fee u j
 | n+1,k,j => via (k-1) fun z =>
   2048*sleep u n z j + (if k=0 then 1 else 8)*via (j+1) (sleep u n z)
end RadiusMini.Trial
