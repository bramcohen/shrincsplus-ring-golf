import VerifierForwardCaps

/-! Specialize the 46 saved records to a parsed digest. Transport the
route and digit bytes across any code preserving their input words. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
open Uniform2752.Digest (Accepted)
open RingDigits (routeOf rankOf digit)

def depth (a : Accepted) :=
  let p := RingDigits.positions a
  Images.Fields.height p.2.1.val p.2.2.2.val

def seed (a : Accepted) := (routeOf a).1.val % 2^depth a
def route (a : Accepted) := (routeOf a).2.val
def value (a : Accepted) (i : Nat) := digit (Alphabet.decode (rankOf a)) i

theorem seed_lt (a : Accepted) : seed a < 2^depth a :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem seed_small (a : Accepted) : seed a < 64 :=
  lt_of_le_of_lt (Nat.mod_le _ _) (routeOf a).1.isLt

/-- The route metadata, all digit bytes and the image's table bytes
that are read by the forward pass. -/
structure Inputs (s : MachineState) (a : Accepted) : Prop where
  owner : (s.getMem 4368).toNat = seed a
  path : (s.getMem 4360).toNat = route a
  digits : ∀ i, i < 47 → (s.getByte (digitAt i)).toNat = value a i
  caps : Caps s

variable {z s t : MachineState} {a : Accepted} {i : Nat}

theorem Inputs.of_unpack (p : RingDigits.AtUnpack z s a) (c : Caps t)
    (keep : ∀ w : Word, w = 4360 ∨ w = 4368 ∨ 5120 ≤ w.toNat ∧ w.toNat < 5168 →
      t.getMem w = s.getMem w) : Inputs t a := by
  refine ⟨?_, ?_, ?_, c⟩
  · rw [keep _ (.inr (.inl rfl)), p.header _ (by decide)]
    change (BitVec.ofNat 64 (seed a)).toNat = seed a
    exact bv_ofNat_toNat_of_lt ((seed_small a).trans (by decide))
  · rw [keep _ (.inl rfl), p.header _ (by decide)]
    change (BitVec.ofNat 64 (route a)).toNat = route a
    exact bv_ofNat_toNat_of_lt ((routeOf a).2.isLt.trans (by decide))
  · intro j h
    have same : t.getByte (digitAt j) = s.getByte (digitAt j) := by
      rw [MachineState.getByte, MachineState.getByte, keep _ (.inr (.inr ?_))]
      rw [alignToDword_toNat, digitAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (show 5120+j < 2^64 by omega)]
      omega
    rw [same]
    exact p.byte j h

theorem Inputs.bounded (p : Inputs s a) : (s.getMem 4368).toNat < 2049 :=
  p.owner.trans_lt ((seed_small a).trans (by decide))

/-- Row i is stored after the i-th shift. Its live width counts
both children of every column of the previous row, capped at 2049. -/
structure Position (a : Accepted) (i : Nat) (w : Word) : Prop
    extends RowWord w (seed a) (route a) i (rowCap i) (value a i) where
  own_lt : (extractHalfword w 0).toNat < min (2^(depth a+i+1)) 2049
  sib_lt : (extractHalfword w 1).toNat < min (2^(depth a+i+1)) 2049
  distinct : extractHalfword w 0 ≠ extractHalfword w 1
  bit : (extractByte w 4).toNat = ((routeOf a).2.val.testBit i).toNat
  fits : (extractByte w 6).toNat ≤ (extractByte w 5).toNat

theorem Guard.position (g : Guard s t) (p : Inputs s a) (hi : i < 46) :
    Position a i (t.getMem (slot i)) := by
  have r := (g.read p.bounded hi).1
  rw [p.owner, p.path, p.caps i hi, p.digits i (by omega)] at r
  have b := in_row (seed_lt a) (route a) i
  refine ⟨r, r.own.trans_lt b.1, r.sib.trans_lt b.2,
    (r.bounds ((seed_small a).trans (by decide))).2.2.1,
    r.turn.trans (Nat.toNat_testBit _ _).symm, ?_⟩
  rw [r.value, r.degree]
  exact digit_le _ _ hi

theorem Inputs.last (p : Inputs s a) :
    (guardDigit s).toNat = value a 46 ∧ value a 46 ≤ 22 ∧
      value a 44 + value a 45 + value a 46 = 22 := by
  have guard := (guard_digits (Alphabet.decode (rankOf a))).2.2
  refine ⟨?_, guard⟩
  rw [guardDigit, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ((s.getByte 5166).isLt.trans (by decide : 2^8 < 2^64))]
  exact p.digits 46 (by decide)

end Alias29.U2752.Verifier.Forward
