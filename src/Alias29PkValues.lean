import Alias29PkQueries

/-! Public-key arithmetic independent of the startup code. -/

namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open Startup
theorem pk_r_mul_mod : 5 * PK_MOD = 2^128-1 := by decide
theorem pkSumOf_lt (x y : Node) : pkSumOf x y < 5 := Nat.mod_lt _ (by decide)
theorem pkRootOf_nat (p : Node × Node) (a : BitVec 256) :
    (pkRootOf p a).toNat = pkSumOf p.1 p.2 + 5 * (a.toNat % PK_MOD) := by
  have hl := pkSumOf_lt p.1 p.2
  rw [pkRootOf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold PK_MOD;omega)]

#print axioms pkRootOf_nat
end Alias29.Images.Pk
