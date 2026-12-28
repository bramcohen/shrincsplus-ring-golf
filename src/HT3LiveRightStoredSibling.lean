import HT3LiveRightSiblingRead
import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps the first word of frame 512, so it is still the start address of the first
record when it was that address in the parent state of the first return. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.stored_sibling {m : Mode} {r s u : MachineState} {a : BitVec 256}
    (par : HT3.FirstEntry.Parent r s) (e : RightEntry m s u a) :
    TopSeek.word u (Frames.addr 512) 0 = 0x4bbb50 := by
  rw [← par.start,← TopSeek.first_eq,← TopSeek.first_eq]
  unfold TopSeek.first
  rw [e.sibling_read]

#print axioms RightEntry.stored_sibling
end Alias29.U2752.HT3.Launch
