import Uniform2752ScreenCensus

/-! §3.4. A 64-bit expression for the three-tier index of the 2,752
verifier. The inputs are the chain number and step counting upwards
from the bottom. `Row.schedule` counts downwards from the top.
The packed offsets are a choice of implementation of the two public
lists. This file makes no assumptions about a particular code image. -/

namespace Alias29.U2752.VerifyChains.Fold
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false

abbrev W := BitVec 64
abbrev word := BitVec.ofNat 64

/-- One low nibble per absorbing chain, in increasing order. -/
def bias (m i : W) : W :=
  let offsets : W := if m = 6 then 0x420415320 else 0x630315420
  (offsets >>> (i <<< 2)) &&& 15

def waitSteps (i : W) : W := if i < 4 then 0 else if i < 6 then 2 else 3
def flipPair (i : W) : W := if i = 5 ∨ i = 7 then 1 else 0

/-- Two or three special rounds at the top use pairs of earlier
absorbing endpoints. The other rounds rotate through ordinary pairs. -/
def select (m offset t swap depth : W) : W :=
  if depth < t then
    if t = 3 ∧ depth = 0 then m + 2
    else m + ((depth + 2 - t + swap) &&& 1)
  else (offset + (depth - t)) % m

def slot (r : Row) (chain step : W) : W :=
  let i := chain - word r.plain
  let m := word r.pairs
  select m (bias m i) (waitSteps i) (flipPair i) (word (r.width - 2) - step)

/-- Address of the header word in a 72-byte pair block. -/
def pointer (p : W) : W := 0x3608 + (p <<< 6) + (p <<< 3)

theorem shape : ∀ l : Fin 4, let r := layer l.val
    (r.plain = 12 ∨ r.plain = 13) ∧ (r.pairs = 6 ∨ r.pairs = 7) ∧
      (r.width = 43 ∨ r.width = 54) := by decide +kernel

theorem controls : ∀ (l : Fin 4) (i : Fin 9), let r := layer l.val
    (bias (word r.pairs) (word i.val)).toNat = r.offset i.val ∧
    (waitSteps (word i.val)).toNat = Row.delay i.val ∧
    (flipPair (word i.val)).toNat = Row.swap i.val ∧
    r.offset i.val < r.pairs ∧ Row.swap i.val ≤ 1 ∧
    (Row.delay i.val = 0 ∨ Row.delay i.val = 2 ∨ Row.delay i.val = 3) := by
  decide +kernel

private theorem select_eq (m offset t swap depth : W) (hm : m.toNat ≤ 7)
    (ho : offset.toNat < m.toNat) (hs : swap.toNat ≤ 1) (hd : depth.toNat < 54)
    (ht : t.toNat = 0 ∨ t.toNat = 2 ∨ t.toNat = 3) :
    (select m offset t swap depth).toNat =
      if depth.toNat < t.toNat then
        if t.toNat = 3 ∧ depth.toNat = 0 then m.toNat + 2
        else m.toNat + (depth.toNat - (t.toNat - 2) + swap.toNat) % 2
      else (offset.toNat + (depth.toNat - t.toNat)) % m.toNat := by
  unfold select
  simp only [BitVec.lt_def]
  split
  · simp only [BitVec.toNat_eq (x := t), BitVec.toNat_eq (x := depth)]
    change BitVec.toNat (if t.toNat = 3 ∧ depth.toNat = 0 then m + 2 else (_ : W)) = _
    split
    · rw [BitVec.toNat_add]
      change (m.toNat + 2) % 2 ^ 64 = m.toNat + 2
      omega
    · rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_add,
        BitVec.toNat_sub, BitVec.toNat_add]
      change (m.toNat + ((((2 ^ 64 - t.toNat + (depth.toNat + 2) % 2 ^ 64) % 2 ^ 64 +
        swap.toNat) % 2 ^ 64) &&& 1)) % 2 ^ 64 = _
      rw [Nat.and_one_is_mod]
      omega
  · rw [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_sub]
    congr 1
    omega

theorem slot_eq (l : Fin 4) (i : Fin 9) (st : Nat)
    (h : st ≤ (layer l.val).width - 2) :
    let r := layer l.val
    (slot r (word (r.plain + i.val)) (word st)).toNat =
      r.schedule i (r.width - 2 - st) := by
  let r := layer l.val
  obtain ⟨hn,hm,hw⟩ := shape l
  obtain ⟨hb,ht,hs,ho,sw,del⟩ := controls l i
  have idx : word (r.plain + i.val) - word r.plain = word i.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    dsimp only [r]
    omega
  have depth : (word (r.width - 2) - word st).toNat = r.width - 2 - st := by
    simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    dsimp only [r]
    omega
  have m : (word r.pairs).toNat = r.pairs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    dsimp only [r]
    omega
  dsimp only [slot, Row.schedule]
  rw [idx, select_eq]
  · rw [m,hb,ht,hs,depth]
  · rw [m]; dsimp only [r]; omega
  · rw [m,hb]; exact ho
  · rw [hs]; exact sw
  · rw [depth]; dsimp only [r]; omega
  · rw [ht]; exact del

theorem pointer_eq (p : W) :
    pointer p = word (0x3600 + 72 * p.toNat + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pointer, word, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (((0x3608 + p.toNat * 2 ^ 6 % 2 ^ 64) % 2 ^ 64 + p.toNat * 2 ^ 3 % 2 ^ 64) % 2 ^ 64) = _
  omega

#print axioms shape
#print axioms controls
#print axioms slot_eq
#print axioms pointer_eq
end Alias29.U2752.VerifyChains.Fold
