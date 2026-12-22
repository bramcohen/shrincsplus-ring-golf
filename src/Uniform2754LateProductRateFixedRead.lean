import Uniform2754LateProductRateBand
import Uniform2754LateProductRateRadix

namespace Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

def fixedRate (u b e l : ℕ) (i o : Bool) (t : ℕ) : ℕ × ℕ :=
  (2^544, Raw.matrix u b e l (2^544) ((2^544)^29) (28-(e+l)) i o t)

theorem fixed_read {u b k e l t s : ℕ} {i o : Bool}
    (hb : b < 8) (h : k+e+l ≤ 28) (ht : t < 3) (hs : s ≤ k+e+l) :
    Raw.readRate (fixedRate u b e l i o t) k s = K u b k e l i o t s :=
  read_fixed (t:=⟨t,ht⟩) h hs fun j hj =>
    RapidRank.channel_bound hb (show j+e+l ≤ 28 by omega) i o _

#print axioms fixed_read
end Uniform2754.LateProduct.Fast
