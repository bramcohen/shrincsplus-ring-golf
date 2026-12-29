import HT3LiveAfterAppendRetained
import HT3LiveAdvancedRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the advanced lazy state extends a retained range over the first 389340 leaf words from the start of the append, by both the append steps and its own steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.prefix_range {h : Hash} {initial s x z y t f : MachineState} {i k j p : Nat}
    (b : Advanced .sign h s x z y t f i k j) (marks : Retained.Range h initial z 0 389340 p) :
    Retained.Range h initial f 0 389340 (p+k+j) :=
  b.retained_range (b.prior.retained_range marks)

#print axioms Advanced.prefix_range
end Alias29.U2752.HT3.Launch.Group.Lazy
