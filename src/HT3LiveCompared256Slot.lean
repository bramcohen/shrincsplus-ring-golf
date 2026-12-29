import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the hash slot is 0x48f470. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.hash_slot {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) : TopHash.slot t = 0x48f470 := by
  apply BitVec.eq_of_toNat_eq
  rw [TopHash.slot, b.result.frame]
  exact b.finish

#print axioms Compared256.hash_slot
end Alias29.U2752.HT3.Launch.Group
