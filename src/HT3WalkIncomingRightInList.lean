import HT3WalkSlotInList
import Top2752RootLayout

/-! Statement and proofs; built by the lead before landing.

The right pointer of an incoming root offer is a whole record of frame 3's current list. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem incoming_right_inList {s : MachineState} {j : Nat}
    {H : Alias29.U2752.Top.Heap} {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} {c : Nat}
    (layout : Alias29.U2752.Top.Mem.RootSearch.Layout s H)
    (kr : Alias29.U2752.Top.Mem.Kid s 3 (H 3).es lr c (H 3).use)
    (hj : j < (H 3).use.length) :
    Alias29.U2752.SignerLog.HT3Walk.InList s 3 (right s j) := by
  have e : right s j = Alias29.U2752.Top.Mem.slotAt 3 ((H 3).use.getD j 0) := layout.right j hj
  rw [e]
  exact Alias29.U2752.SignerLog.HT3Walk.slot_inList kr.node
    (kr.idx _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))

#print axioms incoming_right_inList
end Alias29.U2752.HT3.Root
