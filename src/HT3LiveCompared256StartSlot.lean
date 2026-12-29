import HT3LiveCompared256Start
import HT3LiveCompared256Slot

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the hash slot lies 32 bytes after the hash start. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.start_slot {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) :
    (TopHash.start t).toNat + 32 * 1 = (TopHash.slot t).toNat := by
  rw [b.hash_start, b.hash_slot]
  decide +kernel

#print axioms Compared256.start_slot
end Alias29.U2752.HT3.Launch.Group
