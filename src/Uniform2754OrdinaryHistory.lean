import Alias29PinWideCombo
import Alias29PinWideDouble
import Alias29PinWideQuoted
import Alias29PinWidePlain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {g : H → Status}
abbrev Plan (H : Type) := H → Option Wide.Ticket
def subplan (i o : Plan H) := ∀ j t, i j = some t → o j = some t
structure Menu (q z : ℕ) (r : H → Run) (x : Row H 8) where
 choices : Finset (Plan H × ℚ)
 low : ∀ e ∈ choices, 0 ≤ e.2
 dark : ∀ e ∈ choices, ∀ j t, e.1 j = some t → r j = .dark
 cover : ∀ o, approved 32 q z (deficient r 8 x) r o →
  1 ≤ ∑ e ∈ choices, if subplan e.1 o then e.2 else 0
variable {q z u : ℕ} {key : X → Fin u} {M N : H → ℚ} {V : H → Finset X}
 {r : H → Run} {m : H → Bool} {T : ℕ → ℕ → ℚ} {x : Row H 8}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
