import HT3LazyCompareStep64Keep
import HT3LaunchRefilledStep64

/-! Statement and proofs; built by the lead before landing.

After the left comparison in frame 256, the step word of frame 64 is still two. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem Compared256.step64 {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) : word t (addr 64) 24 = 2 :=
  (compare_step64_keep b).trans b.source.step64

#print axioms Compared256.step64
end Alias29.U2752.HT3.Launch.Group
