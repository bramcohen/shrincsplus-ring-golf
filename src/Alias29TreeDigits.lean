import Alias29TreePolyInputs
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem accessValid_of_align8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat (BitVec.ofNat 64 a) 8
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact hhi)
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact h8)

def coefsOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, X => X % P_F :: coefsOf n (X / P_F)

#print axioms accessValid_of_align8
end Alias29.Images.FieldTree
