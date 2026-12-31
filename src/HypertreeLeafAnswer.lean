import VerificationStages
import Alias29StartBase
namespace Alias29.U2752.LeafAnswer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open VerifyPlan (candidate)
set_option autoImplicit false
abbrev Node := BitVec 129
abbrev Answer := BitVec 256
def width (i : Fin 4) : Nat := if candidate.doubled i then 119 else 120
def residue (a : Answer) := (a.extractLsb' 128 64).toNat % 131
def value (i : Fin 4) (a : Answer) :=
 (a.extractLsb' 0 (width i)).toNat + residue a * 2^width i
def node (i : Fin 4) (a : Answer) : Node := .ofNat 129 (value i a)
theorem widths : [width 0, width 1, width 2, width 3] = [120,119,119,120] ∧
 ∀ i, width i = 119 ∨ width i = 120 := by decide +kernel
theorem bound (i : Fin 4) (a : Answer) :
  value i a < 131 * 2^width i ∧ 131 * 2^width i < 2^128 := by
 have q : residue a < 131 := Nat.mod_lt _ (by decide)
 have low := (a.extractLsb' 0 (width i)).isLt
 unfold value
 rcases widths.2 i with h|h <;> rw [h] at low ⊢ <;> omega
theorem node_nat (i : Fin 4) (a : Answer) : (node i a).toNat = value i a := by
 obtain ⟨lt, small⟩ := bound i a
 rw [node, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
def gap (r : Word) : Word := ((6#64 >>> (r.toNat % 64)) &&& 1#64) + 8#64
theorem shifts : ∀ i : Fin 4,
  let g := gap (.ofNat 64 i.val)
  g.toNat % 64 = 128 - width i ∧ (0#64 - g).toNat % 64 = width i - 64 := by
 decide +kernel
def upper (g m q : Word) :=
 ((m <<< (g.toNat % 64)) >>> (g.toNat % 64)) |||
  (rv64_remu q 131#64 <<< ((0#64 - g).toNat % 64))
theorem parts (i : Fin 4) (a : Answer) :
  (node i a).extractLsb' 0 64 = a.extractLsb' 0 64 ∧
  (node i a).extractLsb' 64 64 = upper (gap (.ofNat 64 i.val))
   (a.extractLsb' 64 64) (a.extractLsb' 128 64) := by
 have q : (rv64_remu (a.extractLsb' 128 64) 131#64).toNat = residue a :=
  rv64_remu_toNat _ _ (by decide)
 have fits : residue a < 131 := Nat.mod_lt _ (by decide)
 obtain ⟨left, right⟩ := shifts i
 have w : 64 - (128 - width i) = width i - 64 := by have := widths.2 i; omega
 have small : residue a * 2^(width i - 64) < 2^64 := by
  rcases widths.2 i with h|h <;> rw [h] <;> omega
 constructor
 · apply BitVec.eq_of_toNat_eq
   simp only [BitVec.extractLsb'_toNat, node_nat, value, Nat.shiftRight_zero]
   rcases widths.2 i with h|h <;> rw [h] <;> omega
 · apply BitVec.eq_of_toNat_eq
   rw [upper, left, right, BitVec.toNat_or, bv_shl_shr_toNat _ _ (by omega), w,
    BitVec.toNat_shiftLeft, q, Nat.shiftLeft_eq, Nat.mod_eq_of_lt small,
    ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift (Nat.mod_lt _ (by positivity))]
   simp only [BitVec.extractLsb'_toNat, node_nat, value, Nat.shiftRight_eq_div_pow,
    pow_zero, Nat.div_one]
   rcases widths.2 i with h|h <;> rw [h] <;> omega
#print axioms widths
#print axioms bound
#print axioms shifts
#print axioms parts
end Alias29.U2752.LeafAnswer
