import ShrinkTrimWindows2752
import ShrinkTrimW500Panel2752
import ShrinkTrimW501Panel2752
import ShrinkTrimW502Panel2752
import ShrinkTrimW503Panel2752
import ShrinkTrimW511Panel2752
import ShrinkTrimW512Panel2752
import ShrinkTrimW513Panel2752
import ShrinkTrimW523Panel2752
import ShrinkTrimW900Panel2752

/-! ShrinkTrimSlice2752.py, independent Trim checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem numerator_by_rows : ∀ c h, c < 6 → c+h ≤ 28 →
    numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  numerator_of_windows
    Direct.W500.verified
    Direct.W501.verified
    Direct.W502.verified
    Direct.W503.verified
    Direct.W511.verified
    Direct.W512.verified
    Direct.W513.verified
    Direct.W523.verified
    Direct.W900.verified
#print axioms numerator_by_rows
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
