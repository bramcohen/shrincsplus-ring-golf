import HT3WalkAcceptedRightSlot
import HT3WalkSlotInList
import HT3WalkInListMove

/-! Statement and proofs; built by the lead before landing.

After an accepted root search the right pointer register is a whole record of frame 3's current list. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Accepted.right_inList {s t : MachineState} {ra : Word} {i j : Nat}
    {H : Alias29.U2752.Top.Heap} {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} {c : Nat}
    (layout : Alias29.U2752.Top.Mem.RootSearch.Layout s H)
    (kr : Alias29.U2752.Top.Mem.Kid s 3 (H 3).es lr c (H 3).use)
    (out : Accepted s t ra (H 2).use.length (H 3).use.length i j) :
    Alias29.U2752.SignerLog.HT3Walk.InList t 3 (t.getReg .x18) := by
  obtain ⟨a, ha, eq⟩ := out.right_slot layout kr
  exact Alias29.U2752.SignerLog.HT3Walk.InList.move out.mem eq
    (Alias29.U2752.SignerLog.HT3Walk.slot_inList kr.node ha)

#print axioms Accepted.right_inList
end Alias29.U2752.HT3.Root
