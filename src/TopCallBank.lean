import TopCall2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The control area call leaves the whole retained mark bank unchanged. -/
namespace Alias29.U2752.TopCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Leaves.bank {base : Word} {s t : MachineState} (call : Leaves base s t) :
    ∀ q, Retained.Bank q → t.getMem q = s.getMem q := by
  intro q hq
  have high := hq.1
  exact call.frame q (by rintro rfl; exact absurd high (by decide))
    (by rintro rfl; exact absurd high (by decide))

#print axioms Leaves.bank
end Alias29.U2752.TopCall
