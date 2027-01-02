import Uniform2752ScreenCensus

namespace Alias29.U2752.VerifyChains.Fold
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false


section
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
end

abbrev Node := BitVec 129
abbrev Pair := Node × Node

def left (r : Row) (p : Nat) :=
  if p < r.pairs then 2*p else r.plain + 2*(p-r.pairs)

def table (r : Row) (ends : Nat → Node) (p : Nat) : Pair :=
  (ends (left r p), if p < r.pairs ∧ r.plain ≤ 2*p+1 then 0 else ends (left r p+1))

/-- The entire preceding tier suffices. In particular the two middle
chains never read each other, and neither do the last three. -/
structure Prior (r : Row) (i : Fin 9) (p : Nat) : Prop where
  available : p < r.pairs + Row.delay i
  ten : p < 10
  earlier : 2 * Row.delay i ≤ i.val
  first : left r p < r.plain + 2 * Row.delay i
  second : ¬ (p < r.pairs ∧ r.plain ≤ 2*p+1) → left r p + 1 < r.plain + 2 * Row.delay i
  pad : (p < r.pairs ∧ r.plain ≤ 2*p+1) ↔ r.plain = 13 ∧ p = 6

theorem available (l : Fin 4) (i : Fin 9) (j : Nat) :
    let r := layer l.val
    r.schedule i j < r.pairs + Row.delay i := by
  obtain ⟨_,hm,_⟩ := shape l
  dsimp only [Row.schedule]
  split
  · split
    · omega
    · have ht : 2 ≤ Row.delay i := by unfold Row.delay at *; split_ifs at * <;> omega
      omega
  · exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right _ _)

theorem prior (l : Fin 4) (i : Fin 9) (j : Nat) :
    let r := layer l.val
    Prior r i (r.schedule i j) := by
  obtain ⟨hn,hm,_⟩ := shape l
  have md : Row.delay i ≤ 3 := by unfold Row.delay; split_ifs <;> decide
  have first : 2 * Row.delay i ≤ i.val := by unfold Row.delay; split_ifs <;> omega
  have m : (layer l.val).pairs = ((layer l.val).plain + 1) / 2 := rfl
  have hp := available l i j
  refine ⟨hp,by omega,first,?_,?_,by omega⟩
  · unfold left
    split <;> omega
  · intro real
    unfold left
    split <;> omega

variable {r : Row} {i : Fin 9} {p : Nat}

/-- Changing any later endpoint, including a previous chain in the same
tier, leaves the selected pair unchanged. -/
theorem Prior.agree (h : Prior r i p) {a b : Nat → Node}
    (same : ∀ k < r.plain + 2 * Row.delay i, a k = b k) :
    table r a p = table r b p := by
  unfold table
  rw [same _ h.first]
  split
  · rfl
  · next real => rw [same _ (h.second real)]

def fromList (r : Row) (xs : List Node) := table r fun k => xs.getD k 0

/-- The verifier can read from its growing vector of completed
endpoints. Extending this vector to the full layer gives the same pair. -/
theorem Prior.append (h : Prior r i p) (xs ys : List Node)
    (ready : r.plain + 2 * Row.delay i ≤ xs.length) :
    fromList r (xs ++ ys) p = fromList r xs p := by
  apply h.agree
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hk.trans_le ready)]
  rfl

/-- Both payload words come from the actual prefix, except for the
unique padded right endpoint on HT1 and HT3. -/
theorem Prior.read (h : Prior r i p) (xs : List Node)
    (ready : r.plain + 2 * Row.delay i ≤ xs.length) :
    fromList r xs p =
      (xs[left r p]'(h.first.trans_le ready),
       if pad : r.plain = 13 ∧ p = 6 then 0
       else xs[left r p + 1]'((h.second (mt h.pad.mp pad)).trans_le ready)) := by
  unfold fromList table
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.first.trans_le ready),
    Option.getD_some, h.pad]
  split
  · rfl
  · next no =>
    rw [List.getElem?_eq_getElem ((h.second (mt h.pad.mp no)).trans_le ready)]
    rfl

end Alias29.U2752.VerifyChains.Fold
