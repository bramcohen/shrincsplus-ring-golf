import Uniform2754IncompleteD1SeedAdvance
import Uniform2754IncompleteD1SeedLoads

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def sevenTail (r : Row) (z : ℕ × ℕ) :=
  step rankPrice r 5 (step rankPrice r 6 (step rankPrice r 7 (payout z)))

theorem sevenStart {u w : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (pad : 572 ≤ w)
    (z : ℕ × ℕ) :
    let r : Row := ⟨u,28,7⟩
    anchorCost rankPrice r z ≤ seedNext r w (sevenTail r z) / 2^256 := by
  let r : Row := ⟨u,28,7⟩
  have ok : seedFits r 448 = true := by
    apply seedLoaded
    change 28 ∈ seedLoads u
    rcases hu with e|e|e <;> rw [e] <;> decide
  have next := slotAnchor (seedFitsMono ok (by omega : 448 ≤ w)) le_rfl hu
    (by decide : 7 ≤ 27) (by decide : 4 ≤ 7) z
  change anchorCost rankPrice r z ≤
    slotValue r w (slotSeed r w) (step rankPrice r 4 (sevenTail r z)) / 2^256 at next
  rw [seedAdvance ok pad hu le_rfl (by decide : 4 < 7) (by decide : 7 < 8)] at next
  exact next

#print axioms sevenStart
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
