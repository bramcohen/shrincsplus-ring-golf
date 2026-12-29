import HT3LiveNextGroupSteps

/-! Statement and proofs; built by the lead before landing.

The next group state runs from the answer state for 140 instructions at cost 287. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem NextGroup.run {m : Mode} {h : Hash} {s x z y : MachineState}
    (g : NextGroup m h s x z y) : Runs m h z y 140 287 1 := by
  obtain ⟨p,a,b,c,up,_rise,one,_right,two,_left,three,_child,four,_kept⟩ := g.trace
  exact LeafAll.join up (LeafAll.steps (steps_four_eighteen one two three four))

#print axioms NextGroup.run
end Alias29.U2752.HT3.Launch.Group
