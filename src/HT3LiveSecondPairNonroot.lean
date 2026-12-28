import HT3LiveSecondPairRoot
import HT3LiveRowNonroot

/-! Statement and proofs; built by the lead before landing.

In the second pair state after the fourth seek, the frame register differs from the root register. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.nonroot {m : Mode} {h : Hash} {s v t : MachineState} {k : Nat}
    (a : FourthSeek m h s v k) (b : SecondPair m h s v t) : t.getReg .x4 ≠ t.getReg .x6 := by
  rw [b.frame]
  exact Group.live_row_nonroot (j := 257) (by decide) (by decide) (b.root_reg a)

#print axioms SecondPair.nonroot
end Alias29.U2752.HT3.Launch
