import HT3LiveSeekParent
import HT3LiveSeekSlot

/-! Statement and proofs; built by the lead before landing.

A kept search state with the same frame register has its parent before its hash slot whenever the earlier
state has. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Kept.tip_parent_before {s t : MachineState} (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4)
    (before : (TopHash.parent s).toNat + 64 ≤ (TopHash.slot s).toNat) :
    (TopHash.parent t).toNat + 64 ≤ (TopHash.slot t).toNat := by
  rw [k.tip_parent_eq pos, k.tip_slot_eq pos]
  exact before

#print axioms Kept.tip_parent_before
end Alias29.U2752.TopSeek
