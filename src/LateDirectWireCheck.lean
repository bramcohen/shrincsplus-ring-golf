import LateDirectWireLookup
import LateDirectWireRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
open Numeric Numeric.Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {u b n C : ℕ} {Q : Page} {I X : Bank.Run.Values} {P : Bank.Run.Prices}
  {D : Bank.Run.Frame} {K : Bank.Run.Directory}

theorem passed (hu : Width u) (hb : b ≠ 0) (cov : Covered C Q (Twin.page X))
    (h : Checks D K P u b n C I X) :
    Passed (Twin.prices P) u b n C (Twin.page I) Q (sheet D K n b) := by
  constructor
  · intro i a w v eq
    exact fine_ok hu hb cov i a (Twin.pack w) v (hit h i a (Twin.pack w) v eq)
  intro i k v eq
  exact pool_ok hb cov i k v (hit_pool h i k v eq)

def Block (T : Bank.Run.Tape) (P : Bank.Run.Prices) (u b n : ℕ) :=
  Checks (T.slots b) T.directory P (sharedWidth u b) b n (T.bound u n (b+1))
    (T.bill b) (T.short P u n (b+1))

theorem block {T : Bank.Run.Tape} (hu : Width u) (hb : b ≠ 0) (h : Block T P u b n) :
    Passed (Twin.prices P) (sharedWidth u b) b n ((tape T n).bound u n (b+1))
      ((tape T n).bill b) ((tape T n).short (Twin.prices P) u n (b+1)) ((tape T n).slots b) :=
  passed (Tape.width hu b) hb (short_under T P hu n (Nat.succ_ne_zero b)) h

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
