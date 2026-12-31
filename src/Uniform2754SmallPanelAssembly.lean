import Uniform2754SmallUpperShape0
import Uniform2754SmallUpperShape1
import Uniform2754SmallUpperShape2
import Uniform2754SmallUpperShape3
import Uniform2754SmallPanelBook
import Uniform2754ChainDetailedSeal
import Uniform2754ChainDetailedFinish
import Uniform2754ChainDetailedMeanMatch
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000
set_option Elab.async false
theorem catalog (four : Digits.RowShape 4) (five : Digits.RowShape 5) :
  ChainDetailed.Catalog Page.Rows.blob := by
 intro j hj
 interval_cases j
 · exact Digits.Upper.shape0
 · exact Digits.Upper.shape1
 · exact Digits.Upper.shape2
 · exact Digits.Upper.shape3
 · exact four
 · exact five
def LoadPages := ∀ q : ℕ, 2 ≤ q → q ≤ 28 → Book.complete q = true
def AllSupported := ∀ q u b, Standard q u b → Supported q u b
theorem archive (four : Digits.RowShape 4) (five : Digits.RowShape 5)
  (prices : LoadPages) (supports : AllSupported) :
  ChainDetailed.Checks Page.Dataset.store := by
 apply ChainDetailed.checkedRows (catalog four five)
 apply join supports
 intro q u b std
 exact Book.expand (prices q std.1 std.2.1) u b std
end Uniform2754.Small.Panel
