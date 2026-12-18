import Alias29FieldFrame
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 45000

theorem joinNat (x y : Word) (i : Nat) (hx : x.toNat * 2^i < 2^64)
    (hy : y.toNat < 2^i) :
    ((x <<< i) ||| y).toNat = x.toNat * 2^i + y.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx, Nat.mul_comm,
    ←Nat.two_pow_add_eq_or_of_lt hy]

abbrev radix : Word := 274941996890625
def bottom (a b : Word) := a + b*radix
def upper (a b : Word) := rv64_mulhu b radix +
  (if BitVec.ult (bottom a b) (b*radix) then 1 else 0)
def wide (a b : Word) := ((upper a b <<< (16 : Nat)) ||| (bottom a b >>> (48 : Nat)),
  (bottom a b <<< (16 : Nat)) >>> (16 : Nat))

theorem highMul (b : Word) :
    (rv64_mulhu b radix).toNat = b.toNat*274941996890625/2^64 := by
  unfold rv64_mulhu BitVec.zeroExtend
  dsimp only
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_mul,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth_of_le (by decide)]
  have hb := b.isLt
  generalize b.toNat = x at *
  change x*274941996890625%2^128/2^64%2^64 = _
  rw [Nat.mod_eq_of_lt (show x*274941996890625 < 2^128 by omega),
    Nat.mod_eq_of_lt (show x*274941996890625/2^64 < 2^64 by omega)]

theorem addCarry (x y : Nat) (hx : x < 2^64) (hy : y < 2^112) :
    (y/2^64 + (if (x+y%2^64)%2^64 < y%2^64 then 1 else 0))%2^64 = (x+y)/2^64 := by
  split <;> omega

theorem highNat (a b : Word) :
    (upper a b).toNat = (a.toNat+b.toNat*274941996890625)/2^64 := by
  unfold upper bottom
  rw [BitVec.toNat_add,highMul]
  have hc (x y : Word) : (if BitVec.ult (x+y) y then 1 else 0 : Word).toNat =
      if (x.toNat+y.toNat)%2^64 < y.toNat then 1 else 0 := by
    simp only [BitVec.ult,BitVec.toNat_add,decide_eq_true_eq]
    split <;> rfl
  rw [hc]
  have hb : (b*radix).toNat = b.toNat * 274941996890625 % 2^64 := BitVec.toNat_mul _ _
  have ht : b.toNat*274941996890625 < 2^112 := by have := b.isLt;omega
  have h := addCarry _ _ a.isLt ht
  simp only [←hb] at h
  exact h
theorem lowNat (a b : Word) :
    (bottom a b).toNat = (a.toNat+b.toNat*274941996890625)%2^64 := by
  rw [bottom,BitVec.toNat_add,BitVec.toNat_mul,Nat.add_mod_mod]
  rfl

theorem wideNat (a b : Word) (hb : b.toNat < 274941996890625) :
    let n := a.toNat+b.toNat*274941996890625
    (wide a b).1.toNat = n/2^48 ∧ (wide a b).2.toNat = n%2^48 := by
  let n := a.toNat+b.toNat*274941996890625
  have h : n < 2^97 := by have := a.isLt;unfold n;omega
  have hu : (upper a b).toNat = n/2^64 := highNat _ _
  have hl : (bottom a b).toNat = n%2^64 := lowNat _ _
  have ht : (bottom a b >>> (48 : Nat)).toNat = n%2^64/2^48 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hl]
  constructor
  · change ((upper a b <<< (16 : Nat)) ||| (bottom a b >>> (48 : Nat))).toNat = n/2^48
    rw [joinNat (upper a b) (bottom a b >>> (48 : Nat)) 16 (by rw [hu];omega) (by rw [ht];omega),hu,ht]
    omega
  · change ((bottom a b <<< (16 : Nat)) >>> (16 : Nat)).toNat = n%2^48
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,hl]
    omega
#print axioms wideNat
end Alias29.Images.Fields
