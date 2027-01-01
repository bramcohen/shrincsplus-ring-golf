import HT3WalkSlotInList
import Top2752RootLayout

/-! Statement and proofs; built by the lead before landing.

The left pointer of an incoming root offer is a whole record of frame 2's current list. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem incoming_left_inList {s : MachineState} {i : Nat}
    {H : Alias29.U2752.Top.Heap} {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} {c : Nat}
    (layout : Alias29.U2752.Top.Mem.RootSearch.Layout s H)
    (kl : Alias29.U2752.Top.Mem.Kid s 2 (H 2).es lr c (H 2).use)
    (hi : i < (H 2).use.length) :
    Alias29.U2752.SignerLog.HT3Walk.InList s 2 (left s i) := by
  have e : left s i = Alias29.U2752.Top.Mem.slotAt 2 ((H 2).use.getD i 0) := layout.left i hi
  rw [e]
  exact Alias29.U2752.SignerLog.HT3Walk.slot_inList kl.node
    (kl.idx _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))

#print axioms incoming_left_inList
end Alias29.U2752.HT3.Root
