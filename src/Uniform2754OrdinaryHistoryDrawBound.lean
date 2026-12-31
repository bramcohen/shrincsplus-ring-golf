import Uniform2754OrdinaryHistoryDrawBoth
import Uniform2754OrdinaryHistoryDiscount
import Uniform2754OrdinaryExactDraw
import Uniform2754OrdinaryHistoryReplay
import Uniform2754OrdinaryHistoryRemaining
import Uniform2754OrdinaryHistoryEvidenceReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
 {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
 {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}
def charge (rules : Draws.Rules) (fuel q z : ℕ) (d : Fin 4) (m : Paired.Mask)
    (r : H → Choice) (b : H → Run) (V : Finset H) (Y : ∀ x : Row H 8,Menu q z b x)
    (W : Bids H → H → Bool → ℚ) (g : Bids H → H → Status) (T : ℕ → ℕ → ℚ) :=
 avg fun x : Row H 8 =>
  ∑ i ∈ (remaining rules fuel q z d m r b V).choices, ∑ e ∈ (Y x).choices, (i.2 * e.2) *
    amount (W (i.1,e.1)) (g (i.1,e.1)) T
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
