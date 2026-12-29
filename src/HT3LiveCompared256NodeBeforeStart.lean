import HT3LiveCompared256Start

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the node frame ends before the hash start. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.node_before_start {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) : (t.getReg .x4).toNat + 64 ≤ (TopHash.start t).toNat := by
  rw [b.result.frame, b.hash_start]
  decide +kernel

#print axioms Compared256.node_before_start
end Alias29.U2752.HT3.Launch.Group
