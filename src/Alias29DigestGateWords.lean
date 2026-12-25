import Uniform2752DigestLayout
import Alias29Query

/-! Section 3.4. The four words of a message HASH feed the quotient
checks. The first quotient has no separate comparison. It is bounded by
the combined carry check once the arithmetic is known to fit in RV64. -/
namespace Alias29.U2752.DigestGate
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2754.Digest (limbs base p)
open Uniform2752.Digest (good limit layout)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 450000

def v (a : BitVec 256) := unpackWord a 1 >>> 14
def w (a : BitVec 256) := unpackWord a 2 >>> 2
def z (a : BitVec 256) := unpackWord a 3 >>> 1

theorem v_nat (a : BitVec 256) : (v a).toNat = (limbs a.toFin).2.1.val := by
  rw [v, unpackWord, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_mul_right_div_self (a.toNat / 2^64) (2^14) (2^50)

theorem w_nat (a : BitVec 256) : (w a).toNat = (limbs a.toFin).2.2.1.val := by
  rw [w, unpackWord, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  refine (Nat.mod_mul_right_div_self (a.toNat / 2^128) 4 (2^62)).trans ?_
  change _ = a.toNat / 2^64 / 2^14 / 2^50 / 4 % 2^62
  simp only [Nat.div_div_eq_div_mul]
  rfl

theorem z_nat (a : BitVec 256) : (z a).toNat = (limbs a.toFin).2.2.2.val := by
  rw [z, unpackWord, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  change a.toNat / 2^192 % 2^64 / 2 =
    a.toNat / 2^64 / 2^14 / 2^50 / 4 / 2^62 / 2
  rw [Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat / 2^192 < 2^64)]
  simp only [Nat.div_div_eq_div_mul]
  rfl

def combine (x y : Word) : Word :=
  rv64_divu x 87300939375 * 33546 + rv64_divu y 274941996890625

/-- Prove both operations exact even for inputs which will be rejected. -/
theorem combine_nat (x y : Word) :
    (combine x y).toNat = x.toNat / base * 33546 + y.toNat / p := by
  change (x / 87300939375#64 * 33546#64 + y / 274941996890625#64).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_udiv]
  have hx := x.isLt
  have hy := y.isLt
  generalize x.toNat = m at *
  generalize y.toNat = n at *
  change (m / 87300939375 * 33546 % 2^64 + n / 274941996890625) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega : m / 87300939375 * 33546 < 2^64),
      Nat.mod_eq_of_lt (by omega : m / 87300939375 * 33546 + n / 274941996890625 < 2^64)]

def bit (x y : Word) : Word := if BitVec.ult x y then 1 else 0

def flag (x y z : Word) : Word :=
  (bit (rv64_divu y 274941996890625) 16773 &&& bit (rv64_divu z 274941996890625) 33546)
    &&& bit (combine x z) 432605499

private theorem tests (x y z : Word) :
    flag x y z = if y.toNat / p < 16773 ∧ z.toNat / p < 33546 ∧
        x.toNat / base * 33546 + z.toNat / p < limit then 1 else 0 := by
  have div (t : Word) : (rv64_divu t 274941996890625).toNat = t.toNat / p :=
    BitVec.toNat_udiv
  have bits (r s t : Prop) [Decidable r] [Decidable s] [Decidable t] :
      ((if r then 1 else 0 : Word) &&& (if s then 1 else 0)) &&& (if t then 1 else 0) =
        if r ∧ s ∧ t then 1 else 0 := by
    by_cases hr : r <;> by_cases hs : s <;> by_cases ht : t <;> simp only [hr, hs, ht] <;> decide
  simp only [flag, bit, BitVec.ult, decide_eq_true_eq, bits, div, combine_nat]
  rfl

theorem flag_eq (a : BitVec 256) :
    flag (v a) (w a) (z a) = if good a then 1 else 0 := by
  rw [tests, v_nat, w_nat, z_nat]
  apply if_congr _ rfl rfl
  have bound (u t : ℕ) (h : u * 33546 + t < limit) : u < 12896 := by
    unfold limit at h
    omega
  constructor
  · intro h
    exact ⟨bound _ _ h.2.2, h⟩
  · exact fun h => h.2

/-- These are the actual token, high carry and middle quotient fields of
the accepted packet. The low carry (modulo 29) feeds the rectangle. -/
theorem fields {a : BitVec 256} (h : good a) :
    let q := combine (v a) (z a)
    let u := layout ⟨a,h⟩
    (rv64_remu q 75723).toNat = u.2.val ∧
    (rv64_divu q 75723).toNat / 29 = u.1.2.1.val ∧
    (rv64_divu (w a) 274941996890625).toNat = u.1.2.2.2.2.2.val := by
  have mark (q : Word) : (rv64_remu q 75723).toNat = q.toNat % 75723 := BitVec.toNat_umod
  have carry (q : Word) : (rv64_divu q 75723).toNat = q.toNat / 75723 := BitVec.toNat_udiv
  have mid (q : Word) : (rv64_divu q 274941996890625).toNat = q.toNat / p := BitVec.toNat_udiv
  simp only [mark, carry, mid, combine_nat, v_nat, z_nat, w_nat]
  exact ⟨rfl,rfl,rfl⟩

#print axioms v_nat
#print axioms w_nat
#print axioms z_nat
#print axioms combine_nat
#print axioms flag_eq
#print axioms fields
end Alias29.U2752.DigestGate
