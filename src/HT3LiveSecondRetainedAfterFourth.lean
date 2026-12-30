import HT3LiveFourthSeekRetained
import HT3LiveSecondInsertionRetained

/-! Statement and proofs; built by the lead before landing.

In sign mode, the fourth seek followed by the second insertion extends a retained range over the first 389340 leaf words by 456 plus the scan steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondInsertion.retained_range_after_fourth {h : Hash} {initial s v t u : MachineState}
    {k n : Nat} (f : FourthSeek .sign h s v k) (b : SecondInsertion .sign h s v t u)
    (marks : Retained.Range h initial s 0 389340 n) :
    Retained.Range h initial u 0 389340 (n+(456+k)) := by
  have step := b.retained_range (f.retained_range marks)
  rwa [show n+(312+k)+144 = n+(456+k) by omega] at step

#print axioms SecondInsertion.retained_range_after_fourth
end Alias29.U2752.HT3.Launch
