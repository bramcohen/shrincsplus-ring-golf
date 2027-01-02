import Uniform2754ChainWarmProofTracePacketCore
import Uniform2754ChainWarmProofTraceWildReuse
namespace WarmCore.Packet
open Lean Elab Term Meta
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536


def price (D : Sheet) (i : Nat) := D (i/10) (i%10)

def passCached (l : Nat) (a b : Sheet) (len x value : Nat) :=
  decide (inner (price a) x len + 2^500 ≤ Token.large) &&
  fee l (inner (price b) x len) == value
