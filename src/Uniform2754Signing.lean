import Alt131
import Alias29Cycles
namespace Uniform2754.Signing
open Alt131
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
def reserve : Nat := 3508
def acceptance : ℚ := (2^RAW * base * 255^12 * (Q2 * 4379) : Nat) / 2^256
end Uniform2754.Signing
