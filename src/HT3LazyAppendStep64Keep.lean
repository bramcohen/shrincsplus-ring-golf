import HT3LaunchAppend2752

/-! Statement and proofs; built by the lead before landing.

The step word of frame 64 is unchanged by the append at frame 512: it is outside the frame and below the appended slot. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s z y u v t : MachineState} {k : Nat} {w renewed : List Word}

theorem append_step64_keep (out : Appended m h s u v y renewed 512 0x4bbb50 0x4bbb70 1) :
    word y (addr 64) 24 = word u (addr 64) 24 := by
  have keep := out.preserved.keep (addr 64 + 24) (by decide) (by decide) (by decide)
  rw [word, word, show alignToDword (BitVec.ofNat 64 24) = 24 from rfl, keep]

#print axioms append_step64_keep
end Alias29.U2752.HT3.Launch.Group
