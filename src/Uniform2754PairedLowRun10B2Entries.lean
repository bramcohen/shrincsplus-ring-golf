import Uniform2754PairedLowEntries
import Uniform2754PairedLowRun10B2X0
set_option autoImplicit false

/- The 44 columns of `Run10B2.offers` (453 nonzero digits, at most 105 bits each, x ≤ 8, y ∈ {0,1,4,6,8}, z = 0)
are stored values of `raw`, the rate function `trimStage Profile17B7.data 10 8 2 Run10B3.result`.
Only the checked part `part0` (x < 9) is needed. -/
namespace Alias29.PairLite.Tape.P1.Compact.Run10B2
open FastRows Alias29.PairLite.Tape.P1

theorem entries {x y z f k : Nat} (hx : x < 9) (hy : y < 9) (hz : z < 9)
    (hC : offers x y z ≠ 0) (hf : f < 3) (hk : k < 6) (hd : digit (offers x y z) f k ≠ 0) :
    raw false f k x y z + 1 = digit (offers x y z) f k :=
  test_entries part0 (Nat.zero_le x) (by omega) hy hz hC hf hk hd

end Alias29.PairLite.Tape.P1.Compact.Run10B2
