import Uniform2754LateProductRateTransfer
import Uniform2754LateProductRateLift

namespace Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29.Reentry

theorem words_of_matrices (checked : FixedMatrices) {u b k d : ℕ} {i : Bool}
    (hu : Width u) (hb : b < 8) (hk : k+d ≤ 28)
    (used : b=0 → i=false ∧ d=0) :
    RateOK u b k d i (words u b k d i) :=
  words_of_cache hu hb hk used fun _ _ _ _ _ _ h ht hs used' =>
    cache_read_of_matrices checked hu hb h ht hs used'

#print axioms words_of_matrices
end Uniform2754.LateProduct.Fast
