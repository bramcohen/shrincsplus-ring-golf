import HT3LiveLeftComparedStart128
import HT3LiveLeftComparedSlot128

/-! Statement and proofs; built by the lead before landing.

After the compare of the left partner at frame 128, the hash slot lies 32 bytes after the hash start. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.start_slot128 {m : Mode} {u w : MachineState} {d r : Word}
    (c : LeftCompared m u w 128 d r) (a : Waiting128 u) :
    (TopHash.start w).toNat + 32 * 1 = (TopHash.slot w).toNat := by
  rw [c.hash_start128 a, c.hash_slot128 a]
  decide +kernel

#print axioms LeftCompared.start_slot128
end Alias29.U2752.HT3.Launch.Group
