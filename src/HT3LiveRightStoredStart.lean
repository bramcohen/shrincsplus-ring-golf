import HT3LiveRightSourceStart
import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps the first word of frame 513, so it is still the start address of the slot area. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.stored_start {m : Mode} {s t u : MachineState} {a : BitVec 256}
    (e : RightEntry m s u a) (r : RightTip m s t) :
    TopSeek.word u (Frames.addr 513) 0 = 0x4bbcb8 := by
  rw [← r.source_start,← TopSeek.first_eq,← TopSeek.first_eq]
  unfold TopSeek.first
  rw [e.keep (Frames.addr 513) (.inr (by decide)) (.inl (by decide))]

#print axioms RightEntry.stored_start
end Alias29.U2752.HT3.Launch
