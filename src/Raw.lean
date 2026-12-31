import Coverage
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Short2755.Coverage
open Windows
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
structure Raw where
 muLo : ℚ
 heavyM : ℚ
 muHi : ℚ
 fire : ℚ
 off : ℚ
 path : ℚ → ℚ
def Raw.norm (r : Raw) (l : ℚ) : Inputs :=
 ⟨acc*r.muLo*2^127, acc*r.heavyM*2^127, acc*r.muHi*2^127,
  r.fire*2^127, acc^2*r.off*(2^127)^2, l⟩
end Short2755.Coverage
