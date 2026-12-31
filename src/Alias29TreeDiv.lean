import Alias29TreePoly
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
theorem bv_shr_ofNat_toNat (n k : Nat) (hn : n < 2 ^ 64) :
  (BitVec.ofNat 64 n >>> k).toNat = n / 2 ^ k := by
 rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
theorem bv_shr_ofNat_eq (n k : Nat) (hn : n < 2 ^ 64) :
  BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
 apply BitVec.eq_of_toNat_eq
 rw [bv_shr_ofNat_toNat n k hn, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
theorem accessValid_of_align8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) :
  accessValid (BitVec.ofNat 64 a) 8 = true :=
 accessValid_of_nat (BitVec.ofNat 64 a) 8
  (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact hhi)
  (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact h8)
abbrev FIELD_coefs := 0xc8#64
def coefsOf : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, X => X % P_F :: coefsOf n (X / P_F)
private def cfL1 : List (BitVec 32) := (coefsC.drop 54).take 2
private def cfL2 : List (BitVec 32) := (coefsC.drop 57).take 3
private def cfL3 : List (BitVec 32) := (coefsC.drop 61).take 4
shrincs_block cfSymL1 := symRun {} cfL1 0x1000#64 30
shrincs_block cfSymL2 := symRun {} cfL2 0x1000#64 30
shrincs_block cfSymL3 := symRun {} cfL3 0x1000#64 30
private def cfD1 : List (BitVec 32) := (coefsC.drop 46).take 8
private def cfD2 : List (BitVec 32) := (coefsC.drop 65).take 5
shrincs_block cfSymD1 := symRun {} cfD1 0x1000#64 30
shrincs_block cfSymD2 := symRun {} cfD2 0x1000#64 30
end Alias29.Images.FieldTree
