import Uniform2754IncompleteD1SeedLoads
import Uniform2754IncompleteD1SlotStart
import Uniform2754IncompleteD1AnchorPlan
import Uniform2754LatePrefixCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (plan anchorLoad)
set_option Elab.async false
set_option maxRecDepth 16000

theorem seedPlan : ∀ j : Fin 44, j.val ≤ 27 → ∀ k : Fin 3,
    ∀ q ∈ 28::_root_.Uniform2754.D1.Fresh.plan j k, q ∈ seedLoads (Event.width k) := by decide +kernel

theorem plannedStart {j : Fin 44} (short : j.val ≤ 27) (last : 4 ≤ j.val) (k : Fin 3)
    {q w : ℕ} (mem : q ∈ 28::_root_.Uniform2754.D1.Fresh.plan j k) (pad : 448 ≤ w) (z : ℕ × ℕ) :
    let r := rowFor k q j.val
    anchorCost rankPrice r z ≤
      slotValue r w (slotSeed r w) (unrestricted rankPrice r z (r.last-3)) / 2^256 := by
  let r := rowFor k q j.val
  have ok : seedFits r 448 = true := seedLoaded (seedPlan j short k q mem)
  have widths : ∀ l : Fin 3, Event.width l = 16 ∨ Event.width l = 32 ∨ Event.width l = 64 := by
    decide +kernel
  exact slotAnchor (seedFitsMono ok pad) (anchorLoad j k q mem) (widths k) short last z

#print axioms plannedStart
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
