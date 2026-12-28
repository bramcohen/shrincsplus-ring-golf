import HT3LiveTipParentRead

/-! Statement and proofs; built by the lead before landing.

When two states have the same frame register and the same doubleword at offset 16 of the frame, the parent
field read from the second is the parent address held in the first. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem tip_parent_field {u y : MachineState} {j : Nat} (fu : u.getReg .x4 = Frames.addr j)
    (fy : y.getReg .x4 = Frames.addr j) (par : TopHash.parent u = Frames.addr (j/2))
    (mem : y.getMem (Frames.addr j + 16) = u.getMem (Frames.addr j + 16)) :
    TopSeek.field y 20 = Frames.addr (j/2) := by
  rw [TopHash.parent,fu] at par
  unfold TopSeek.field TopSeek.word
  rw [fy]
  change (extractWord32 (y.getMem (Frames.addr j + 16)) 1).zeroExtend 64 = _
  rw [mem]
  exact par

#print axioms tip_parent_field
end Alias29.U2752.HT3.Launch.Group
