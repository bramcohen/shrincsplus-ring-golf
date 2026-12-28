import TopTwins

/-! Statement and proofs; built by the lead before landing.

A word outside the interval from a through d+31 is not the label word of a record lying between a and d. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem flag_apart (a d x q : Word) (room : d.toNat + 32 ≤ MEMORY_BYTES)
    (lo : a.toNat ≤ x.toNat) (hi : x.toNat ≤ d.toNat)
    (out : q.toNat < a.toNat ∨ d.toNat + 32 ≤ q.toNat) : q ≠ x + 24 := by
  have small : MEMORY_BYTES < 2^64 := by decide
  have n : (24 : Word).toNat = 24 := rfl
  intro eq
  have t := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add_of_lt (by omega),n] at t
  omega

#print axioms flag_apart
end Alias29.U2752.TopTwins
