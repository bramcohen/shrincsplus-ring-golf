import HT3RootReturn2752
import Top2752RootLayout

/-! Statement and proofs; built by the lead before landing.

After an accepted root search the left pointer register is the slot of a bounded usable entry of frame 2. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Accepted.left_slot {s t : MachineState} {ra : Word} {i j : Nat}
    {H : Alias29.U2752.Top.Heap} {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} {c : Nat}
    (layout : Alias29.U2752.Top.Mem.RootSearch.Layout s H)
    (kl : Alias29.U2752.Top.Mem.Kid s 2 (H 2).es lr c (H 2).use)
    (out : Accepted s t ra (H 2).use.length (H 3).use.length i j) :
    ∃ a, a < (H 2).es.length ∧ t.getReg .x17 = Alias29.U2752.Top.Mem.slotAt 2 a := by
  have hi := out.first.left
  refine ⟨(H 2).use.getD i 0, kl.idx _ ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  · rw [out.x17]
    exact layout.left i hi

#print axioms Accepted.left_slot
end Alias29.U2752.HT3.Root
