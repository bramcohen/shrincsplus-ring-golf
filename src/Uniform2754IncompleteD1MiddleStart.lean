import Uniform2754IncompleteD1MiddleSeed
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

theorem middleSlot {r : Row} (start : r.start = 0) (block : 4 < r.block)
    (last : 4 < r.last) (lo : 1 < r.width) (hi : r.width ≤ 64)
    (p : Price) (f : State → ℚ) (w : ℕ) :
    slotValue r w (slotSeed r w) (step p r 4 f) =
      slotValue (seedRow r) w (slotSeed (seedRow r) w)
        (step p (seedRow r) 4 (clearSeed f)) := by
  simp only [slotValue,middleStep start block last lo hi]
  rfl

theorem middleStart {r : Row} {w : ℕ} (early : 8 ≤ r.last) (late : r.last ≤ 13)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (hq : r.lanes ≤ 28) (load : r.lanes ∈ seedLoads r.width)
    (pad : 572 ≤ w) (z : ℕ × ℕ) :
    anchorCost rankPrice r z ≤ seedNext (seedRow r) w
      (clearSeed (unrestricted rankPrice r z (r.last-4))) / 2^256 := by
  have start : r.start = 0 := by unfold Row.start Row.block; split <;> omega
  have block : 4 < r.block := by unfold Row.block; omega
  have ok : seedFits r 448 = true := seedLoaded load
  have next := slotAnchor (seedFitsMono ok (by omega : 448 ≤ w)) hq hu
    (by omega) (by omega) z
  rw [show r.last-3 = r.last-4+1 by omega,unrestricted,
    show r.last-(r.last-4) = 4 by omega,
    middleSlot start block (by omega) (by omega) (by omega),
    seedAdvance (r:=seedRow r) ok pad hu hq (by change 4 < 7; decide)
      (by change 7 < 8; decide)] at next
  exact next

#print axioms middleStart
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
