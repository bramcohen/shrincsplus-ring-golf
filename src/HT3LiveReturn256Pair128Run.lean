import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

The append of the return at frame 256 followed by the pair at frame 128 runs in the displayed step and cost counts. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Pair128.run_from256 {m : Mode} {h : Hash} {s t v u w : MachineState}
    (b : Return256 m h s t v u) (c : Pair128 m s u w) :
    Runs m h t w (43 + scanSteps v 1 + 25) (190 + scanSteps v 1 + 25) 1 :=
  LeafAll.join b.append.run (LeafAll.steps c.steps)

#print axioms Pair128.run_from256
end Alias29.U2752.HT3.Launch.Group
