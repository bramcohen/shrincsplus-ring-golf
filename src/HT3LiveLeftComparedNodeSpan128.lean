import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

After the compare of the left partner at frame 128, the node frame register spans 64 bytes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.node_span128 {m : Mode} {u w : MachineState} {d r : Word}
    (c : LeftCompared m u w 128 d r) : TopHash.Span (w.getReg .x4) 64 := by
  rw [c.frame]
  constructor <;> decide

#print axioms LeftCompared.node_span128
end Alias29.U2752.HT3.Launch.Group
