import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the hash slot spans 32 bytes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.slot_span {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) : TopHash.Span (TopHash.slot t) 32 := by
  have v : (TopHash.slot t).toNat = 0x48f470 := by
    rw [TopHash.slot, b.result.frame, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
    exact b.finish
  unfold TopHash.Span
  rw [v]
  constructor <;> decide

#print axioms Compared256.slot_span
end Alias29.U2752.HT3.Launch.Group
