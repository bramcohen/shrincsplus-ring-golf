import SignOwnerMenuStorage
import SignOwnerNextFrames
import SignOwnerFirstTable

/-! Statement and proofs; built by the lead before landing.

The third owner menu, entered at its frame and list of the height with length zero, keeps the word at
the parent record plus 16: that word lies above 0x100000, away from the frame, outside the empty
window of the list and never at the state word of a found record. The last fact comes from the lower bound in the first
component of `search_found` (OwnerTipScan2752.lean:248). -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Scan Scan.Stores OwnerTip
set_option autoImplicit false

variable {s u t : MachineState} {pc : Word} {q : Hash}

theorem Result.parent_link_third {g : Owner.Height}
    (r : Result q s u t pc g.thirdFrame g.thirdList 0) (e : Entry s pc g.thirdFrame g.thirdList 0) :
    t.getMem (g.parentRecord + 16) = s.getMem (g.parentRecord + 16) := by
  have big : 0x100000 ≤ (g.parentRecord + 16).toNat := by cases g <;> decide
  refine r.frame _ (e.outside _ big) ?_ ?_ ?_
  · cases g <;> decide
  · cases g <;> decide
  · intro i eq
    have range := (search_found eq).1
    have key : ∀ g : Owner.Height, (g.parentRecord + 16).toNat + 8 ≤ g.thirdList := by
      intro g; cases g <;> decide +kernel
    have k := key g
    omega

#print axioms Result.parent_link_third
end Alias29.U2752.Signer.OwnerMenu
