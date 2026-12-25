import IssuedSignatures
import HonestSaltWire

/-! §3.2. A 2,752-byte issued signature with two given salt slices.
The salt is a counter modulo 2^92. The other 21,924 bits retain their
relative order and can carry a payload with its own partial parser.
No particular offsets or widths are assumed for the candidate. -/

namespace Alias29.U2752.Issued.SplitSalt
open ShrincsGolf Alias29.Contest.SaltWire
set_option autoImplicit false
set_option exponentiation.threshold 22016

abbrev Buffer := Bytes 2752
abbrev Payload := BitVec 21924

/-! Insert a field at bit position p and compact the remaining bits in
the inverse direction. n and m are the full and compact widths. -/

private def insert (n p : Nat) {k m : Nat} (x : BitVec k) (y : BitVec m) : BitVec n :=
  ((y.extractLsb' p (m-p) ++ x) ++ y.extractLsb' 0 p).setWidth n

private def omitAt (m p k : Nat) {n : Nat} (z : BitVec n) : BitVec m :=
  (z.extractLsb' (p+k) (m-p) ++ z.extractLsb' 0 p).setWidth m

variable {n m k p i : Nat}

private theorem insert_bit (x : BitVec k) (y : BitVec m) (size : m+k = n)
    (inside : p ≤ m) (hi : i < n) :
    (insert n p x y).getLsbD i =
      if i < p then y.getLsbD i
      else if i < p+k then x.getLsbD (i-p) else y.getLsbD (i-k) := by
  rw [insert, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and]
  by_cases before : i < p
  · simp [before]
  rw [if_neg before, if_neg before, BitVec.getLsbD_append]
  by_cases hit : i < p+k
  · rw [if_pos hit, if_pos (by omega)]
  rw [if_neg hit, if_neg (by omega), BitVec.getLsbD_extractLsb']
  simp only [show i-p-k < m-p by omega, decide_true, Bool.true_and,
    show p+(i-p-k) = i-k by omega]

private theorem omit_bit (z : BitVec n) (p k : Nat) (hi : i < m) :
    (omitAt m p k z).getLsbD i = if i < p then z.getLsbD i else z.getLsbD (i+k) := by
  rw [omitAt, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and]
  split
  · rename_i h
    simp [h]
  · simp only [BitVec.getLsbD_extractLsb', show i-p < m-p by omega, decide_true, Bool.true_and,
      show p+k+(i-p) = i+k by omega]

private theorem take_insert (x : BitVec k) (y : BitVec m) (size : m+k = n) (inside : p ≤ m) :
    (insert n p x y).extractLsb' p k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', insert_bit x y size inside (by omega)]
  simp [hj, show ¬p+j < p by omega]

private theorem omit_insert (x : BitVec k) (y : BitVec m) (size : m+k = n) (inside : p ≤ m) :
    omitAt m p k (insert n p x y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [omit_bit _ _ _ hj]
  split
  · rename_i h
    rw [insert_bit _ _ size inside (by omega), if_pos h]
  rw [insert_bit _ _ size inside (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

private theorem put_back (z : BitVec n) (size : m+k = n) (inside : p ≤ m) :
    insert n p (z.extractLsb' p k) (omitAt m p k z) = z := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [insert_bit _ _ size inside hj]
  split
  · rename_i before
    rw [omit_bit _ _ _ (by omega), if_pos before]
  split
  · simp only [BitVec.getLsbD_extractLsb', show j-p < k by omega, decide_true, Bool.true_and,
      show p+(j-p) = j by omega]
  rw [omit_bit _ _ _ (by omega), if_neg (by omega), Nat.sub_add_cancel (by omega)]

/-- Offsets count from the least significant bit. Empty slices may sit
anywhere in the buffer, including inside the other slice. -/
structure Layout where
  lo : Nat
  hi : Nat
  low : Nat
  high : Nat
  total : low + high = 92
  fitLo : lo + low ≤ 22016
  fitHi : hi + high ≤ 22016
  apart : low = 0 ∨ high = 0 ∨ lo + low ≤ hi ∨ hi + high ≤ lo

namespace Layout
variable (l : Layout)

private abbrev mid := 21924 + l.high

/-- Position of the high slice once the low one has been removed. -/
private def shifted := if l.high = 0 then 0 else if l.hi < l.lo then l.hi else l.hi - l.low

private theorem len : l.mid + l.low = 22016 := by
  unfold mid
  have := l.total
  omega

private theorem low_ok : l.lo ≤ l.mid := by
  have := l.len
  have := l.fitLo
  omega

private theorem high_ok : l.shifted ≤ 21924 := by
  have := l.fitLo
  have := l.fitHi
  have := l.apart
  have := l.total
  unfold shifted
  split_ifs <;> omega

private theorem compact_high (z : Buffer) :
    (omitAt l.mid l.lo l.low z).extractLsb' l.shifted l.high = z.extractLsb' l.hi l.high := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := l.high_ok
  have := l.apart
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    omit_bit _ _ _ (show l.shifted+j < l.mid by unfold mid; omega)]
  unfold shifted
  split_ifs <;> congr 2 <;> omega

/-- Low and high refer to significance, independent of physical order. -/
def pieces (r : Salt) : BitVec l.low × BitVec l.high :=
  let v := BitVec.ofNat 92 r.val
  (v.extractLsb' 0 l.low, v.extractLsb' l.low l.high)

def join (x : BitVec l.low) (y : BitVec l.high) : Salt := (y ++ x).toNat

theorem join_pieces (r : Salt) : l.join (l.pieces r).1 (l.pieces r).2 = r := by
  have len : 92 = l.high + l.low := by have := l.total; omega
  have eq : (l.pieces r).2 ++ (l.pieces r).1 = (BitVec.ofNat 92 r.val).cast len := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_append, BitVec.getLsbD_cast]
    split
    · rename_i h
      simp [pieces, h]
    · simp only [pieces, BitVec.getLsbD_extractLsb', show j-l.low < l.high by omega,
        decide_true, Bool.true_and, show l.low+(j-l.low) = j by omega]
  apply ZMod.val_injective
  rw [join, ZMod.val_natCast, eq, BitVec.toNat_cast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ZMod.val_lt r), Nat.mod_eq_of_lt (ZMod.val_lt r)]

theorem pieces_join (x : BitVec l.low) (y : BitVec l.high) :
    l.pieces (l.join x y) = (x,y) := by
  have len : l.high + l.low = 92 := by have := l.total; omega
  have bound : (y ++ x).toNat < 2^92 := by rw [← len]; exact (y ++ x).isLt
  have eq : BitVec.ofNat 92 (l.join x y).val = (y ++ x).cast len := by
    apply BitVec.eq_of_toNat_eq
    rw [join, BitVec.toNat_ofNat, ZMod.val_natCast, BitVec.toNat_cast,
      Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt bound]
  unfold pieces
  rw [eq]
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · simp [BitVec.getLsbD_append, hj]
  · simp [BitVec.getLsbD_append, hj]

def readSalt (z : Buffer) : Salt :=
  l.join (z.extractLsb' l.lo l.low) (z.extractLsb' l.hi l.high)

def payload (z : Buffer) : Payload :=
  omitAt 21924 l.shifted l.high (omitAt l.mid l.lo l.low z)

def put (r : Salt) (b : Payload) : Buffer :=
  insert 22016 l.lo (l.pieces r).1 (insert l.mid l.shifted (l.pieces r).2 b)

theorem read_put (r : Salt) (b : Payload) : l.readSalt (l.put r b) = r := by
  rw [readSalt, ← l.compact_high, put, take_insert _ _ l.len l.low_ok,
    omit_insert _ _ l.len l.low_ok, take_insert _ _ rfl l.high_ok, join_pieces]

theorem payload_put (r : Salt) (b : Payload) : l.payload (l.put r b) = b := by
  rw [payload, put, omit_insert _ _ l.len l.low_ok, omit_insert _ _ rfl l.high_ok]

theorem rebuild (z : Buffer) : l.put (l.readSalt z) (l.payload z) = z := by
  rw [put, readSalt, pieces_join, payload, ← l.compact_high]
  exact (congrArg (insert 22016 l.lo (z.extractLsb' l.lo l.low))
    (put_back _ rfl l.high_ok)).trans (put_back z l.len l.low_ok)

/-- Replace only the two salt fields of any buffer. -/
def restamp (r : Salt) (z : Buffer) : Buffer := l.put r (l.payload z)

theorem overwrite (r t : Salt) (z : Buffer) :
    l.restamp r (l.restamp t z) = l.restamp r z := by rw [restamp, restamp, payload_put]; rfl

theorem unchanged (r : Salt) (z : Buffer) (j : Nat) (hj : j < 22016)
    (lo : j < l.lo ∨ l.lo + l.low ≤ j) (hi : j < l.hi ∨ l.hi + l.high ≤ j) :
    (l.restamp r z).getLsbD j = z.getLsbD j := by
  have keep (t : Salt) : (l.put r (l.payload z)).getLsbD j =
      (l.put t (l.payload z)).getLsbD j := by
    have := l.low_ok
    have := l.len
    have := l.apart
    simp only [put, insert_bit _ _ l.len l.low_ok hj]
    by_cases h : j < l.lo
    · rw [if_pos h, if_pos h, insert_bit _ _ rfl l.high_ok (show j < l.mid by omega),
        insert_bit _ _ rfl l.high_ok (show j < l.mid by omega)]
      unfold shifted
      split_ifs <;> first | rfl | omega
    · rw [if_neg h, if_neg h, if_neg (by omega), if_neg (by omega),
        insert_bit _ _ rfl l.high_ok (show j-l.low < l.mid by omega),
        insert_bit _ _ rfl l.high_ok (show j-l.low < l.mid by omega)]
      unfold shifted
      split_ifs <;> first | rfl | omega
  exact (keep (l.readSalt z)).trans (congrArg (fun b : Buffer => b.getLsbD j) (l.rebuild z))
end Layout

/-- Any recovering payload codec can use the whole remaining space.
Its parser may reject malformed or noncanonical encodings. -/
structure Codec (B : Type) where
  encode : B → Payload
  decode : Payload → Option B
  recover : ∀ b, decode (encode b) = some b

variable {B : Type} (l : Layout) (c : Codec B)

def wire : Wire 2752 Salt (Salt × B) where
  stamp t b := (t, b.2)
  salt := l.readSalt
  pack b := l.put b.1 (c.encode b.2)
  parse z := (c.decode (l.payload z)).map (Prod.mk (l.readSalt z))
  stamped t b := l.read_put t _
  recover b := by rw [l.read_put, l.payload_put, c.recover]; rfl

theorem read_parsed {z : Buffer} {b : Salt × B} (h : (wire l c).parse z = some b) :
    l.readSalt z = b.1 := by
  change (c.decode (l.payload z)).map (Prod.mk (l.readSalt z)) = some b at h
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- The salt can be replaced in a raw buffer even before parsing.
An invalid payload remains invalid. -/
theorem parse_restamp (r : Salt) (z : Buffer) :
    (wire l c).parse (l.restamp r z) =
      ((wire l c).parse z).map ((wire l c).stamp r) := by
  simp only [wire, Layout.restamp, Layout.read_put, Layout.payload_put]
  cases c.decode (l.payload z) <;> rfl

theorem pack_stamp (r : Salt) (b : Salt × B) :
    (wire l c).pack ((wire l c).stamp r b) = l.restamp r ((wire l c).pack b) := by
  simp only [wire, Layout.restamp, Layout.payload_put]

/-- When the payload parser accepts only canonical bytes, the combined
parser has exactly the same property. -/
theorem canonical (strict : ∀ x b, c.decode x = some b → c.encode b = x)
    (z : Buffer) (b : Salt × B) :
    (wire l c).parse z = some b ↔ (wire l c).pack b = z := by
  constructor
  · intro h
    change (c.decode (l.payload z)).map (Prod.mk (l.readSalt z)) = some b at h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    change l.put (l.readSalt z) (c.encode x) = z
    rw [strict _ _ hx, l.rebuild]
  · rintro rfl
    exact (wire l c).recover b

/-- A concrete lossless codec for an unstructured 21,924-bit payload. -/
def raw : Codec Payload := ⟨id, some, fun _ => rfl⟩

theorem raw_exact (z : Buffer) (b : Salt × Payload) :
    (wire l raw).parse z = some b ↔ (wire l raw).pack b = z :=
  canonical l raw (fun _ _ h => (Option.some.inj h).symm) z b

#print axioms Layout.join_pieces
#print axioms Layout.pieces_join
#print axioms Layout.read_put
#print axioms Layout.payload_put
#print axioms Layout.rebuild
#print axioms Layout.overwrite
#print axioms Layout.unchanged
#print axioms wire
#print axioms read_parsed
#print axioms parse_restamp
#print axioms pack_stamp
#print axioms canonical
#print axioms raw_exact
end Alias29.U2752.Issued.SplitSalt
