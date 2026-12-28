import TopTwinsScan

/-! Statement and proofs; built by the lead before landing.

A twin scan over zero earlier entries leaves all memory unchanged. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Outcome.zero_mem (o : Outcome s t 0) : ∀ q, t.getMem q = s.getMem q := by
  rcases o with ⟨_,_,mem⟩ | ⟨i,lt,_⟩
  · exact mem
  · exact absurd lt (Nat.not_lt_zero i)

#print axioms Outcome.zero_mem
end Alias29.U2752.TopTwins
