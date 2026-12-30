import ReaderOwnerHalves2752
import MenuChainSpec2752

/-! Unsigned endpoint representation and the five operand words.
See ReaderOwnerPackets2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift bv_shl_shr_toNat)
open Alias29.U2752.Signer.MenuChain (Triple unpack packet zero)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 640
set_option maxHeartbeats 2000000

def Represents (t : Triple) (x : Endpoint) : Prop :=
  t.lo.toNat + t.mid.toNat * 2^64 + t.hi.toNat * 2^128 = x.val

theorem Represents.unique {t : Triple} {x y : Endpoint}
    (a : Represents t x) (b : Represents t y) : x = y :=
  Fin.ext (Eq.trans (Eq.symm a) b)

theorem Represents.parts {t : Triple} {x : Endpoint} (a : Represents t x) :
    t.hi.toNat < 2 ∧ t.hi.toNat = x.val / 2^128 ∧
      t.lo.toNat + t.mid.toNat * 2^64 = x.val % 2^128 := by
  unfold Represents at a
  have := t.lo.isLt
  have := t.mid.isLt
  have := x.isLt
  omega

theorem zeroRep : Represents zero 0 := by rfl

theorem addShift (a b : Word) (k : ℕ) (hk : k ≤ 64) (small : a.toNat < 2^k) :
    (a ||| b <<< k).toNat = a.toNat + b.toNat % 2^(64-k) * 2^k := by
  have h := nat_lor_eq_add_of_shift (b := b.toNat % 2^(64-k)) small
  rw [Nat.shiftLeft_eq] at h
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    show (2:ℕ)^64 = 2^(64-k)*2^k by rw [← pow_add,Nat.sub_add_cancel hk],
    Nat.mul_mod_mul_right,h]

theorem unpackRep (a : Ans) : Represents (unpack a) (menuDec a) := by
  let r := (a.extractLsb' 128 64).toNat % 131
  let v := BitVec.ofNat 64 r
  have hr : r < 131 := Nat.mod_lt _ (by decide)
  have val : v.toNat = r := by unfold v; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let b := a.extractLsb' 64 64
  have cut : ((b <<< (7:ℕ)) >>> (7:ℕ)).toNat = b.toNat % 2^57 :=
    bv_shl_shr_toNat b 7 (by decide)
  have mid : (unpack a).mid.toNat = b.toNat % 2^57 + r%128 * 2^57 := by
    change (((b <<< (7:ℕ)) >>> (7:ℕ)) ||| (v <<< (57:ℕ))).toNat = _
    rw [addShift ((b <<< (7:ℕ)) >>> (7:ℕ)) v 57 (by decide) (by rw [cut]; exact Nat.mod_lt _ (by decide)),cut,val] <;> rfl
  have high : (unpack a).hi.toNat = r/128 := by
    change (v >>> (7:ℕ)).toNat = _
    rw [BitVec.toNat_ushiftRight,val,Nat.shiftRight_eq_div_pow] <;> rfl
  unfold Represents
  rw [mid,high]
  change (a.extractLsb' 0 64).toNat + (b.toNat % 2^57 + r%128 * 2^57) * 2^64 +
    r/128 * 2^128 = a.toNat % 2^121 + r * 2^121
  unfold b
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  omega

def eight (w : ℕ → Word) : ℕ :=
  (w 0).toNat + (w 1).toNat*2^64 + (w 2).toNat*2^128 + (w 3).toNat*2^192 +
  (w 4).toNat*2^256 + (w 5).toNat*2^320 + (w 6).toNat*2^384 + (w 7).toNat*2^448

theorem packedEight (w : ℕ → Word) : (packWords 8 w).toNat = eight w := by
  rw [packWords_toNat]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.mul_zero,
    pow_zero,Nat.mul_one]
  <;> rfl

theorem queryOfEight (w : ℕ → Word) (p : Place) (a : Atom) (h : eight w = a.code p) :
    mkQuery 1 le_rfl w = a.query p := by
  have eq : packWords 8 w = BitVec.ofNat 512 (a.code p) := by
    apply BitVec.eq_of_toNat_eq
    rw [packedEight,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a.bound p)]
  exact congrArg (fun x : BitVec 512 => (⟨0,x⟩ : Query)) eq

theorem word62 (l h : Word) :
    (l >>> (2:ℕ) ||| h <<< (62:ℕ)).toNat = l.toNat / 4 + h.toNat % 4 * 2^62 := by
  have lo : (l >>> (2:ℕ)).toNat = l.toNat / 4 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] <;> rfl
  rw [addShift (l >>> (2:ℕ)) h 62 (by decide) (by rw [lo]; have := l.isLt; omega),lo] <;> rfl

theorem word63 (l h : Word) :
    (l >>> (1:ℕ) ||| h <<< (63:ℕ)).toNat = l.toNat / 2 + h.toNat % 2 * 2^63 := by
  have lo : (l >>> (1:ℕ)).toNat = l.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] <;> rfl
  rw [addShift (l >>> (1:ℕ)) h 63 (by decide) (by rw [lo]; have := l.isLt; omega),lo] <;> rfl

theorem ringEight (hdr tag : Word) {l r : Triple} {x y : Endpoint}
    (left : Represents l x) (right : Represents r y) :
    eight (packet hdr tag l r) =
      hdr.toNat + tag.toNat*2^64 + y.val*2^254 + x.val*2^383 := by
  have hl := left.parts.1
  have hr := right.parts.1
  have fit : (r.mid >>> (2:ℕ) ||| r.hi <<< (62:ℕ)).toNat < 2^63 := by
    rw [word62]
    have := r.mid.isLt
    omega
  have three : (r.lo <<< (62:ℕ)).toNat = r.lo.toNat % 4 * 2^62 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      show (2:ℕ)^64 = 4*2^62 by decide,Nat.mul_mod_mul_right]
  unfold Represents at left right
  simp only [eight,packet,three,addShift _ _ 63 (by decide) fit,word62,word63,
    BitVec.toNat_zero,Nat.zero_mul,Nat.add_zero]
  omega

#print axioms Represents.unique
#print axioms Represents.parts
#print axioms zeroRep
#print axioms addShift
#print axioms unpackRep
#print axioms packedEight
#print axioms queryOfEight
#print axioms word62
#print axioms word63
#print axioms ringEight
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
