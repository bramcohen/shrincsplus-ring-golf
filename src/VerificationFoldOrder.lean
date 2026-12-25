import VerificationFoldPairs

/-! §3.4. Select the same pair from the upward step counter or the
downward remaining count. The latter uses the chain number in bits
28–32 of the live header. Only the caller knows the code and registers. -/

namespace Alias29.U2752.VerifyChains.Fold
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false

def liveSlot (r : Row) (header count : W) : W :=
  let i := ((header >>> 28) &&& 31) - word r.plain
  let m := word r.pairs
  select m (bias m i) (waitSteps i) (flipPair i) (count - 1)

theorem digit_field (low c st : Nat) (small : low < 2^28) (hc : c < 32) :
    ((word (low + c * 2^28 + st * 2^33) >>> 28) &&& 31) = word c := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  change (_ &&& (2^5 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A live round starts at step `st` with `n+1` steps left, so its
depth from the top is `n`. No such obligation is made for a zero digit. -/
structure Round (r : Row) (i : Fin 9) (st n : Nat) : Prop where
  top : st + (n+1) = r.width - 1
  step_lt : st + (n+1) < 128
  depth : r.width - 2 - st = n
  plain : r.plain ≤ 13
  slot_eq : (slot r (word (r.plain + i.val)) (word st)).toNat = r.schedule i n
  order : Prior r i (r.schedule i n)

theorem round (l : Fin 4) (i : Fin 9) {len : Nat} (ok : len < (layer l.val).width)
    (j : Fin len) :
    let r := layer l.val
    Round r i (r.width - 1 - len + j.val) (len - (j.val+1)) := by
  obtain ⟨hn,_,hw⟩ := shape l
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_, prior _ _ _⟩
  rw [slot_eq l i _ (by omega)]
  congr 1
  omega

variable {r : Row} {i : Fin 9} {st n : Nat}

/-- The header and count here have the live formats of x13 and x16.
The `+8` offset skips the saved high-bit mask before the packet. -/
theorem Round.live (h : Round r i st n) (l leaf : Nat) (header count : W)
    (hdr : header = word (l%16 * 2^12 + leaf%4096 * 2^16 +
      (r.plain+i.val)%32 * 2^28 + st * 2^33))
    (rem : count = word (n+1)) :
    let p := r.schedule i n
    (liveSlot r header count).toNat = p ∧
      pointer (liveSlot r header count) = word (0x3600 + 72*p + 8) := by
  have small : r.plain + i.val < 32 := by have := h.plain; omega
  have cnt : count - 1 = word (r.width - 2) - word st := by
    rw [rem]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := h.top
    have := h.step_lt
    change (2^64 - 1 + (n+1) % 2^64) % 2^64 = _
    omega
  have e : liveSlot r header count = slot r (word (r.plain + i.val)) (word st) := by
    rw [hdr, Nat.mod_eq_of_lt small]
    dsimp only [liveSlot, slot]
    rw [digit_field _ _ _ (by omega) small, cnt]
  rw [e, pointer_eq, h.slot_eq]
  exact ⟨rfl, rfl⟩

/-- A template already built at tier entry agrees with the pair
selected from the final vector. Its contents can be specified by
any predicate, for instance the six fixed words of a pair block. -/
theorem Round.template (h : Round r i st n) (P : Nat → Pair → Prop)
    (xs ys : List Node) (len : r.plain + 2 * Row.delay i ≤ xs.length)
    (saved : ∀ k < r.pairs + Row.delay i, P k (fromList r xs k)) :
    P (r.schedule i n) (fromList r (xs ++ ys) (r.schedule i n)) := by
  rw [h.order.append xs ys len]
  exact saved _ h.order.available

#print axioms digit_field
#print axioms round
#print axioms Round.live
#print axioms Round.template
end Alias29.U2752.VerifyChains.Fold
