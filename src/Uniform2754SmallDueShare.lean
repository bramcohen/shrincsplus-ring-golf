import Uniform2754OrdinaryHistoryMarks
import Uniform2754SmallDueWindow
import Alias29ContactsPairShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500
variable {H : Type} [Fintype H] [DecidableEq H]
 {b u : ℕ} {g : H → Status} {w : Window}
namespace Duty
structure LegalFits (b : ℕ) (g : H → Status) (w : Window) : Prop extends FullFits b g w where
 ready : History2754Arrival.domain b g
 marks : History2754Arrival.unique g
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
