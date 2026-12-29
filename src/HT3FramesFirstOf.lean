import HT3Descent2752
import HT3FramesKeptRegs
import HT3HeapKept

/-! Statement and proofs; built by the lead before landing.

The frame installer's exit state followed by the seek dispatch that keeps the registers and memory gives the first tip state at the dispatch's target. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem First.of_kept {p q : Word} {s t v : MachineState} (e : Exit p s t)
    (k : TopSeek.Kept t v) (pc : v.pc = q) (frame : v.getReg .x4 = addr 512) :
    First q s v :=
  ⟨pc, frame, (k.regs _ (by decide)).trans e.start, (k.regs _ (by decide)).trans e.batch,
    (k.regs _ (by decide)).trans e.saved, (k.regs _ (by decide)).trans e.radix,
    (k.regs _ (by decide)).trans e.last, e.kept_regs k, Heap.kept e k⟩

#print axioms First.of_kept
end Alias29.U2752.HT3.Frames
