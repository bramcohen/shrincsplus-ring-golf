import HT3LiveRightSourceParent
import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps the parent word of frame 513, so it is still the address of frame 256. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.stored_parent {m : Mode} {s t u : MachineState} {a : BitVec 256}
    (r : RightTip m s t) (e : RightEntry m s u a) :
    TopSeek.word u (Frames.addr 513) 20 = Frames.addr 256 := by
  rw [← r.source_parent]
  change (extractWord32 (u.getMem (Frames.addr 513 + 16)) 1).zeroExtend 64 =
    (extractWord32 (s.getMem (Frames.addr 513 + 16)) 1).zeroExtend 64
  rw [e.keep (Frames.addr 513 + 16) (.inr (by decide)) (.inl (by decide))]

#print axioms RightEntry.stored_parent
end Alias29.U2752.HT3.Launch
