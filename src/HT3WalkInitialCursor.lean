import Top2752ScanRep

/-! Statement and proofs; built by the lead before landing.

After the frames are installed, the root cursor is idle at the start. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem initial_cursor {s t : MachineState} (heap : Alias29.U2752.HT3.Frames.Heap 823 s t)
    (l r : Shape) : Cursor t 1 (St.init l) (St.init r) 0 [] := by
  have root := fields_words (by decide : 1 < 824) (heap.readback 1 le_rfl (by decide))
  exact ⟨by rw [init_es]; rfl, by rw [init_es]; rfl, .inl ⟨root.cur, rfl, root.step⟩⟩

#print axioms initial_cursor
end Alias29.U2752.Top.Mem
