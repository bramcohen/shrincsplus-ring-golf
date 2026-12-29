import HT3LaunchUp2752

/-! Statement and proofs; built by the lead before landing.

The first ascent keeps the register 6 value of its starting state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstAscent.ref_eq {m : Mode} {h : Hash} {s v : MachineState} (a : FirstAscent m h s v) :
    v.getReg .x6 = s.getReg .x6 := by
  obtain ⟨u,_,frame,_,back⟩ := a.trace
  exact (back.regs .x6 (by decide)).trans (frame.regs .x6 (by decide))

#print axioms FirstAscent.ref_eq
end Alias29.U2752.HT3.Launch
