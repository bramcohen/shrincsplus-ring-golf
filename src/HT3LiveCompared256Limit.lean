import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the end word of frame 256 is below the installed limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.finish_lt_limit {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) :
    (TopSeek.word t (Frames.addr 256) 4).toNat <
      (((Frames.limit 256 (Frames.lists 256)).truncate 32).zeroExtend 64).toNat := by
  rw [b.finish]
  decide +kernel

#print axioms Compared256.finish_lt_limit
end Alias29.U2752.HT3.Launch.Group
