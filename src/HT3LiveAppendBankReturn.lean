import HT3LiveTwinAppendedAbove
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

After the twin scan of an offered tip, every word of the retained bank is as it was before the offer. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem Offered.exit_bank {m : Mode} {h : Hash} {u v y : MachineState} {j n : Nat} {a d base : Word}
    (b : Offered m h u v j a d n) (out : TopTwins.Exit v y n base) :
    ∀ q, Retained.Bank q → y.getMem q = u.getMem q := by
  intro q bank
  exact b.exit_above out q (Nat.le_trans b.input.high.2.1 bank.1)

#print axioms Offered.exit_bank
end Alias29.U2752.HT3.Launch.Group
