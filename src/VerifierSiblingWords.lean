import VerifierTopWords

/-! Division of a two-limb path quotient by 131, residue arithmetic
on the low 120 bits and insertion of the independent high digit. -/
namespace Alias29.U2752.Verifier.Sibling
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Last (wide)
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem join32 (a b : Word) (ha : a.toNat < 2^32) (hb : b.toNat < 2^32) :
    ((a <<< 32) ||| b).toNat = a.toNat * 2^32 + b.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : a.toNat <<< 32 < 2^64),
    ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

def mid (a b : Word) := (rv64_remu b 131 <<< 32) ||| (a >>> 32)
def last (a b : Word) :=
  (rv64_remu (mid a b) 131 <<< 32) ||| ((a <<< 32) >>> 32)

theorem split_eq (a b : Word) :
    wide (rv64_divu (last a b) 131 ||| (rv64_divu (mid a b) 131 <<< 32))
      (rv64_divu b 131) = wide a b / 131 ∧
    (rv64_remu (last a b) 131).toNat = wide a b % 131 := by
  have rem (x : Word) : (rv64_remu x 131).toNat = x.toNat % 131 := BitVec.toNat_umod
  have div (x : Word) : (rv64_divu x 131).toNat = x.toNat / 131 := BitVec.toNat_udiv
  have hm : (mid a b).toNat = b.toNat % 131 * 2^32 + a.toNat / 2^32 := by
    rw [mid, join32, rem, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · rw [rem]; omega
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hl : (last a b).toNat = (mid a b).toNat % 131 * 2^32 + a.toNat % 2^32 := by
    rw [last, join32, rem, bv_shl_shr_toNat _ _ (by decide)]
    · rw [rem]; omega
    · rw [bv_shl_shr_toNat _ _ (by decide)]; omega
  rw [wide, BitVec.or_comm, join32, div, div, div, rem, wide]
  · omega
  · rw [div]; omega
  · rw [div]; omega

/-- The two shifts mask off the independent high eight bits. The
modulus is small enough to square the weight before reducing again. -/
def labelWord (a b d : Word) :=
  let w := rv64_remu (1#64 <<< 32) d
  rv64_remu (rv64_remu ((b <<< 8) >>> 8) d * (w*w) + rv64_remu a d) d

theorem label_eq (a b d : Word) (pos : 0 < d.toNat) (small : d.toNat ≤ 512) :
    (labelWord a b d).toNat = wide a b % 2^120 % d.toNat := by
  have nz : d ≠ 0#64 := by intro e; rw [e] at pos; contradiction
  have bound (x : ℕ) : x % d.toNat ≤ 512 := (Nat.mod_lt _ pos).le.trans small
  have square := Nat.mul_le_mul (bound (2^32)) (bound (2^32))
  have prod := Nat.mul_le_mul (bound (b.toNat % 2^56)) square
  have sum := Nat.add_le_add prod (bound a.toNat)
  have low : wide a b % 2^120 = b.toNat % 2^56 * (2^32 * 2^32) + a.toNat := by
    unfold wide
    omega
  simp only [labelWord, rv64_remu_toNat _ d nz, BitVec.toNat_add, BitVec.toNat_mul,
    bv_shl_shr_toNat _ 8 (by decide), show 64-8 = 56 by decide,
    show (1#64 <<< 32).toNat = 2^32 by rfl]
  rw [Nat.mod_eq_of_lt (square.trans_lt (by decide)), Nat.mod_eq_of_lt (prod.trans_lt (by decide)),
    Nat.mod_eq_of_lt (sum.trans_lt (by decide)), low]
  exact ((Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))).add
    (Nat.mod_modEq _ _)

theorem insert_eq (a b d : Word) (ok : wide a b < 2^120) (digit : d.toNat < 131) :
    wide a (b ||| (d <<< 56)) = wide a b + d.toNat * 2^120 := by
  unfold wide at ok ⊢
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega : d.toNat <<< 56 < 2^64),
    nat_lor_eq_add_of_shift (by omega : b.toNat < 2^56)]
  omega

end Alias29.U2752.Verifier.Sibling
