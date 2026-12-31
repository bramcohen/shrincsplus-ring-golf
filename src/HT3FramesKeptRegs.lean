import HT3Frames2752
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

The frame writer and the seek dispatch together preserve every register outside the writer's and the dispatch's scratch sets. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Exit.kept_regs {p : Word} {s t v : MachineState} (e : Exit p s t)
    (k : TopSeek.Kept t v) : RegsPreserved (clobber ++ TopSeek.scratch) s v :=
  e.kept.trans k.regs (fun _ hr => List.mem_append_left _ hr)
    (fun _ hr => List.mem_append_right _ hr)

#print axioms Exit.kept_regs
end Alias29.U2752.HT3.Frames
