import Uniform2754ChainBinsReplay
import Alias29CostLiteral
import Uniform2754PolicyCore
import Alias29Settled
import Uniform2754Margin
import Uniform2754Host
import Uniform2754RetainedLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
abbrev Support (H : Type) := ℕ → (H → Kind) → Prop
omit [DecidableEq H] in
variable {D : Support H} {F : ℕ → Table H}
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
