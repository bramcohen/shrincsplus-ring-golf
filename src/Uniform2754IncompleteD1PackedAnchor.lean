import Uniform2754IncompleteD1PackedFit
import Uniform2754IncompleteD1PackedEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def packedOutput (r : Row) (w : ℕ) :=
  packedClass w (runRows r w (r.last-3) (seedRows r))

def packedPrice (r : Row) (w : ℕ) (z : ℕ × ℕ) :=
  ceilDiv (classCost z (packedOutput r w)) r.lanes.factorial

theorem packedChecked {r : Row} {w b : ℕ} (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (short : r.last ≤ 27) (last : 4 ≤ r.last)
    (ok : runReady r w b (r.last-3) (seedRows r) = true) (z : ℕ × ℕ) :
    anchorCost rankPrice r z ≤ (packedPrice r w z : ℚ) / 2^256 := by
  refine (jumpAnchor hq hu short last z).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [seedEq r w _ (seedFit last ok)]
  have phase : runPhase r (r.last-3) = 0 := by
    unfold runPhase
    split <;> omega
  have le := runRowsLe z (by omega) ok
  rw [phase,packedClassEq] at le
  refine (div_le_div_of_nonneg_right le (by positivity : (0:ℚ) ≤ r.lanes.factorial)).trans ?_
  exact ceilDiv_bound _ (Nat.factorial_pos _)

#print axioms packedChecked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
