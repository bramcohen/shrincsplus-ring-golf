import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At a seek state on frame j, an empty parent update with the list destination d of the frame gives the
slot of the table as d. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u : MachineState} {w : List Word} {j : Nat} {d : Word}

theorem live_tip_slot (a : Seeking m s u w j)
    (e : EmptyParent u (Frames.addr j) (Frames.addr (j/2)) d 1) : TopHash.slot u = d := by
  rw [TopHash.slot,a.frame]
  have h := e.finish
  change (extractWord32 (u.getMem (Frames.addr j + 0#64)) 1).zeroExtend 64 = d at h
  rw [BitVec.add_zero] at h
  exact h

#print axioms live_tip_slot
end Alias29.U2752.HT3.Launch.Group
