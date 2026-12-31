import Alias29StartBase
namespace Alias29.U2752.Verifier.Combine
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
abbrev Width (n : Nat) : Prop := n = 0 ∨ n = 62 ∨ 64 < n ∧ n < 128
def low (n : Nat) (a b : Word) := (a.toNat + b.toNat * 2^64) % 2^n
def value (n : Nat) (a b high : Word) := low n a b + high.toNat * 2^n
def limbs (x y z : Word) := x.toNat + (y.toNat + z.toNat * 2^64) * 2^64
theorem readback {x y z : Word} {v : Nat} (h : limbs x y z = v) :
  x.toNat = v % 2^64 ∧ y.toNat = v / 2^64 % 2^64 ∧ z.toNat = v / 2^128 := by
 unfold limbs at h
 omega
private theorem insert (x y : Word) (k : Nat) (hk : 0 < k) (bound : k < 64) :
  (((x <<< (64-k)) >>> (64-k)) ||| (y <<< k)).toNat +
   (y >>> (64-k)).toNat * 2^64 = x.toNat % 2^k + y.toNat * 2^k := by
 have p : (2 : Nat)^64 = 2^(64-k) * 2^k := by
  rw [← pow_add, Nat.sub_add_cancel bound.le]
 rw [BitVec.toNat_or, bv_shl_shr_toNat _ _ (by omega), show 64-(64-k) = k by omega,
  BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight,
  Nat.shiftRight_eq_div_pow, p, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq,
  nat_lor_eq_add_of_shift (Nat.mod_lt _ (by positivity)), Nat.add_assoc,
  ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (y.toNat / _), Nat.mod_add_div]
theorem nonce (a b high : Word) : limbs high 0 0 = value 0 a b high := by
 simp [limbs, value, low, Nat.mod_one]
theorem top (a b high : Word) :
  limbs (((a <<< 2) >>> 2) ||| (high <<< 62)) (high >>> 2) 0 = value 62 a b high := by
 have h : low 62 a b = a.toNat % 2^62 := by unfold low; omega
 rw [value, h, limbs, show (0 : Word).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
 exact insert a high 62 (by decide) (by decide)
theorem wide (a b high w : Word) (hw : 64 < w.toNat) (bound : w.toNat < 128) :
  let i := (w - 64).toNat % 64
  let j := (128 - w).toNat % 64
  limbs a (((b <<< j) >>> j) ||| (high <<< i)) (high >>> j) = value w.toNat a b high := by
 have i : (w - 64).toNat % 64 = w.toNat - 64 := by
  rw [BitVec.toNat_sub, show (64 : Word).toNat = 64 by rfl]
  omega
 have j : (128 - w).toNat % 64 = 64 - (w.toNat - 64) := by
  rw [BitVec.toNat_sub, show (128 : Word).toNat = 128 by rfl]
  omega
 have p : (2 : Nat)^w.toNat = 2^64 * 2^(w.toNat-64) := by
  rw [← pow_add, Nat.add_sub_of_le hw.le]
 dsimp only
 rw [i, j, limbs, insert b high _ (by omega) (by omega), value, low, p, Nat.mod_mul,
  Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt, Nat.add_mul_div_right _ _ (by decide),
  Nat.div_eq_of_lt a.isLt, Nat.zero_add]
 ring
#print axioms readback
#print axioms nonce
#print axioms top
#print axioms wide
end Alias29.U2752.Verifier.Combine
