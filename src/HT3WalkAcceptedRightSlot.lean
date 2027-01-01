import HT3RootReturn2752
import Top2752RootLayout

/-! Statement and proofs; built by the lead before landing.

After an accepted root search the right pointer register is the slot of a bounded usable entry of frame 3. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Accepted.right_slot {s t : MachineState} {ra : Word} {i j : Nat}
    {H : Alias29.U2752.Top.Heap} {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} {c : Nat}
    (layout : Alias29.U2752.Top.Mem.RootSearch.Layout s H)
    (kr : Alias29.U2752.Top.Mem.Kid s 3 (H 3).es lr c (H 3).use)
    (out : Accepted s t ra (H 2).use.length (H 3).use.length i j) :
    ∃ a, a < (H 3).es.length ∧ t.getReg .x18 = Alias29.U2752.Top.Mem.slotAt 3 a := by
  have hi := out.first.right
  refine ⟨(H 3).use.getD j 0, kr.idx _ ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  · rw [out.x18]
    exact layout.right j hi

#print axioms Accepted.right_slot
end Alias29.U2752.HT3.Root
