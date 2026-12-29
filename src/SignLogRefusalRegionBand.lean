import SignLogRefusalRetry2752

/-! Statement and proofs; built by the lead before landing.

Every address in the refusal region lies in the band from 0x58000 to 0x70000. -/
namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Region.band (q : Word) (h : Region q) : 0x58000 ≤ q.toNat ∧ q.toNat < 0x70000 := by
  rcases h with a | a | ⟨i, hi, e⟩
  · omega
  · omega
  · have eq := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
    omega

#print axioms Region.band
end Alias29.U2752.SignerLog.Refusal
