import Uniform2754SmallBlob
import Uniform2754ChainCompactRows
import Uniform2754ChainBinsTransfer
namespace Uniform2754.Small.Digits
open Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill ChainCompact.Page.Rows

def RowShape (j : ℕ) :=
  ∀ k ≤ 8, ∀ m ≤ 4, k+m ≤ 8 → (j=0 → m=0) →
    confirms (rowWidth j) (rowBlock j) k m 0 0 (blob j k 0 m) = true ∧
    (0 < m → 4 ≤ j → ∀ r, (r=1 ∨ r=2 ∨ r=5 ∨ r=6) →
      confirms (rowWidth j) (rowBlock j) k (m-1) 1 r (blob j k r m) = true)

end Uniform2754.Small.Digits
