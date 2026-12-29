import SignLogRefusalRetry2752

/-! Statement and proofs; built by the lead before landing.

An address below the first bitmap or above the log image lies outside the refusal region. -/
namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Region.outside_of_bounds (q : Word) (h : q.toNat < 0x58000 ∨ 0xff6000 ≤ q.toNat) :
    ¬ Region q := by
  rintro (a | a | ⟨i, hi, e⟩)
  · omega
  · omega
  · have eq := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
    omega

#print axioms Region.outside_of_bounds
end Alias29.U2752.SignerLog.Refusal
