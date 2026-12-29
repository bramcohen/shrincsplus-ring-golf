import HT3LiveCompared256Start

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the hash start is eight byte aligned. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.start_aligned {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) : (TopHash.start t).toNat % 8 = 0 := by
  rw [b.hash_start]
  decide +kernel

#print axioms Compared256.start_aligned
end Alias29.U2752.HT3.Launch.Group
