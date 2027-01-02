import Uniform2752OfferClass
import Uniform2754CallsUpper
/-!
# The 2,752 owner blocks, the common set G and the concrete Layout

Ground truth for the owner packets:
* owner joins: generators/owner_image_2752.py `_owner_frames` (HEADER = (6 << 8) + (h-1-d) << 28,
  plus 1 << 16 per frame of a row) and ht3_image_2752.py `_ports` (word 1 = the position, written
  once) and `_pair` (words 2–5 = the two child values, words 6, 7 = 0). The root frame offers
  instead of joining, so the hashed heights are below 5 and the indices below 32.
* menu: sign_image_2752.py `menu` (741–870): ring packets have word 0 = (S[4320] << 8) | 231, and
  the owner root has word 0 = hi bits at 40/41 | (5 << 8), word 1 = S[4320] | owner << 48.
  These are the 2,754 `Ring.packet` and `Root.packet` layouts (the menu aliases the 2,754 code at
  0x3094–0x31a4).

Contents:
* `joinWords`, `joinPacket`, `join_match`: for labels below 2^128 each word of the 2,752 owner join
  packet is the corresponding word of the 2,754 `Wire.upper p (.merge h i) x y`.
* `offer_match`: likewise word by word, the layer-0 judge draw `OfferClass.words 0 (p % 512)
  (p / 512) …` and `Wire.upper p .offer x y`.
* `ownerPlace`: the place of a ring unary/quarter/half (`w0 / 256`), owner root (`w1 % 2^48`) and owner
  join (`w1`) packet, by `classifyQuery`. `posAddr`: the leaf address of a position,
  `p = a + 2^9 b + 2^19 c + 2^28 d`. `ownerAddr := ownerPlace.bind posAddr`.
* `inG`, `G2752`: the math worker's G: `.prf`, `.wotsChain` at every layer, the layer-3 HT
  classes, `.pkMerge`, `.pkRepeat0`, `.pkRepeat1`.
* `row2752 q := kindRow (classifyQuery q) q`: HT tips and joins (`htOfKind`, the body of
  `MaskLayout.htAddr` at the kind level), else judge draws (`offerAddr2752`: at layer 0 the
  position `(w0 >> 12) % 512 + 512 · w1`, the owner-block reading), else owner packets.
* `place_offer`, `place_merge`, `place_ring`, `place_root`: each place reading recovers the
  position from the 2,754 `Wire.upper` / `Ring.packet` / `Root.packet` words, for all labels.
  `classes2752 := ⟨row2752, G2752, hG⟩` with `hG` proved; `layout2752 D := classes2752.layout D`.

Every `Ring.packet` kind the classifier names (`.ringUnary`, `.ringQuarter`, `.ringHalf`) is read
at `w0 / 256`, so Lₚ's ring cells (degrees 0–6, row < 2) are all in the owner block.
Not claimed: that every owner-row cell the owner search reads freshly is in one of these classes,
and the machine invariants that the place words equal S[4320].
-/
namespace Alias29.U2752.MaskClasses
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)
open Alias29.U2752.OfferClass (offerOf offerWords offerAddr)
open Uniform2752.Reuse.Mask (Addr treeAddr Classes)
open Uniform2754.Calls.Wire (Place Channel upper hi lo)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000

/-- The 2,752 owner join packet words. -/
def joinWords (h i p x y : ℕ) : ℕ → BitVec 64
  | 0 => BitVec.ofNat 64 (6 * 2 ^ 8 + i * 2 ^ 16 + h * 2 ^ 28)
  | 1 => BitVec.ofNat 64 p
  | 2 => BitVec.ofNat 64 (x % 2 ^ 64)
  | 3 => BitVec.ofNat 64 (x / 2 ^ 64)
  | 4 => BitVec.ofNat 64 (y % 2 ^ 64)
  | 5 => BitVec.ofNat 64 (y / 2 ^ 64)
  | _ => BitVec.ofNat 64 0

def joinPacket (h i p x y : ℕ) : Query := mkQuery 1 (by decide) (joinWords h i p x y)

/-- For labels below 2^128 the eight words of the 2,752 owner join packet, read as the
`packWords` sum (its value by `packWords_toNat`), are the 2,754 `Wire.upper p (.merge h i) x y`. -/
theorem toNat_zero64 : (0 : BitVec 64).toNat = 0 := rfl

theorem join_match (p : Place) (h : Fin 5) (i : Fin 32) (x y : Uniform2754.Calls.Wire.Label)
    (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128) :
    (∑ j ∈ Finset.range 8, (joinWords h i p x y j).toNat * 2 ^ (64 * j)) =
      upper p (.merge h i) x y := by
  have hp := p.isLt; have hh := h.isLt; have hi' := i.isLt
  have hxh : x.val / 2 ^ 128 = 0 := Nat.div_eq_of_lt hx
  have hyh : y.val / 2 ^ 128 = 0 := Nat.div_eq_of_lt hy
  have hxl : x.val % 2 ^ 128 = x.val := Nat.mod_eq_of_lt hx
  have hyl : y.val % 2 ^ 128 = y.val := Nat.mod_eq_of_lt hy
  have e0 : (6 * 2 ^ 8 + i.val * 2 ^ 16 + h.val * 2 ^ 28) % 2 ^ 64 =
      6 * 2 ^ 8 + i.val * 2 ^ 16 + h.val * 2 ^ 28 := Nat.mod_eq_of_lt (by omega)
  have e1 : p.val % 2 ^ 64 = p.val := Nat.mod_eq_of_lt (by omega)
  have e3 : x.val / 2 ^ 64 % 2 ^ 64 = x.val / 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
  have e5 : y.val / 2 ^ 64 % 2 ^ 64 = y.val / 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, joinWords, BitVec.toNat_ofNat,
    BitVec.toNat_zero, e0, e1, e3, e5, Nat.mod_mod, upper, Uniform2754.Calls.Wire.header,
    Uniform2754.Calls.Wire.second, hi, lo, hxh, hyh, hxl, hyl]
  norm_num
  omega

/-- The payload words of two labels below 2^128: low and high words of each. -/
def labelWords (x y : ℕ) (k : Fin 4) : BitVec 64 :=
  BitVec.ofNat 64 (if k.val = 0 then x % 2 ^ 64 else if k.val = 1 then x / 2 ^ 64
    else if k.val = 2 then y % 2 ^ 64 else y / 2 ^ 64)

/-- Likewise for the layer-0 judge draw with leaf `p % 512`, parent `p / 512` and payload the
two labels: `Wire.upper p .offer x y`. -/
theorem offer_match (p : Place) (x y : Uniform2754.Calls.Wire.Label) (hx : x.val < 2 ^ 128)
    (hy : y.val < 2 ^ 128) :
    (∑ j ∈ Finset.range 8, (OfferClass.words 0 (p.val % 512) (p.val / 512)
      (labelWords x.val y.val) j).toNat * 2 ^ (64 * j)) = upper p .offer x y := by
  have hp := p.isLt
  have hxh : x.val / 2 ^ 128 = 0 := Nat.div_eq_of_lt hx
  have hyh : y.val / 2 ^ 128 = 0 := Nat.div_eq_of_lt hy
  have hxl : x.val % 2 ^ 128 = x.val := Nat.mod_eq_of_lt hx
  have hyl : y.val % 2 ^ 128 = y.val := Nat.mod_eq_of_lt hy
  have e0 : (p.val % 512 * 4096 + (4 + 256 * 0)) % 2 ^ 64 = p.val % 512 * 4096 + 4 :=
    Nat.mod_eq_of_lt (by omega)
  have e1 : p.val / 512 % 2 ^ 64 = p.val / 512 := Nat.mod_eq_of_lt (by omega)
  have w2 : (labelWords x.val y.val 0).toNat = x.val % 2 ^ 64 := by
    simp only [labelWords, BitVec.toNat_ofNat]; exact Nat.mod_mod _ _
  have w3 : (labelWords x.val y.val 1).toNat = x.val / 2 ^ 64 := by
    show (BitVec.ofNat 64 (x.val / 2 ^ 64)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have w4 : (labelWords x.val y.val 2).toNat = y.val % 2 ^ 64 := by
    show (BitVec.ofNat 64 (y.val % 2 ^ 64)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_mod _ _
  have w5 : (labelWords x.val y.val 3).toNat = y.val / 2 ^ 64 := by
    show (BitVec.ofNat 64 (y.val / 2 ^ 64)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, OfferClass.words, BitVec.toNat_ofNat,
    toNat_zero64, w2, w3, w4, w5, e0, e1,
    upper, Uniform2754.Calls.Wire.header, Uniform2754.Calls.Wire.second, hi, lo, hxh, hyh, hxl, hyl]
  norm_num
  omega

/-- The leaf address of an owner position `a + 2^9 b + 2^19 c + 2^28 d`. -/
def posAddr (n : ℕ) : Option Addr :=
  if h : n / 2 ^ 9 % 1024 < 992 ∧ n / 2 ^ 28 < 412 then
    some (.leaf (⟨n % 512, Nat.mod_lt _ (by decide)⟩, ⟨n / 2 ^ 9 % 1024, h.1⟩,
      ⟨n / 2 ^ 19 % 512, Nat.mod_lt _ (by decide)⟩, ⟨n / 2 ^ 28, h.2⟩))
  else none

/-- The place of an owner-row packet of kind `k`: ring unary/quarter/half, owner root, owner join. -/
def placeOf (k : PacketKind) (q : Query) : Option ℕ :=
  match k with
  | .ringUnary => some ((unpackWord q.2 0).toNat / 256)
  | .ringQuarter => some ((unpackWord q.2 0).toNat / 256)
  | .ringHalf => some ((unpackWord q.2 0).toNat / 256)
  | .bgsOwnerRoot _ => some ((unpackWord q.2 1).toNat % 2 ^ 48)
  | .bgsMerkle _ _ => some (unpackWord q.2 1).toNat
  | _ => none

def ownerPlace (q : Query) : Option ℕ := placeOf (classifyQuery q) q

def ownerAddr (q : Query) : Option Addr := (ownerPlace q).bind posAddr

/-- The math worker's G (FailureScope §2.2): coefficient, all chains, HT3 and key calls. -/
def inG : PacketKind → Prop
  | .prf => True
  | .wotsChain _ _ _ _ _ => True
  | .htLeafFirst l _ _ => l = 3
  | .htLeafAgain l _ _ => l = 3
  | .htMerkle l _ _ _ _ => l = 3
  | .pkMerge => True
  | .pkRepeat0 => True
  | .pkRepeat1 => True
  | _ => False

def G2752 : Set Query := {q | inG (classifyQuery q)}

theorem offerOf_class {q : Query} {o : OfferClass.Offer} (h : offerOf q = some o) :
    ∃ n, classifyQuery q = .offer n := by
  unfold offerOf at h
  split_ifs at h with h1 h2
  unfold classifyQuery
  rw [if_neg h1, if_neg h2]
  unfold offerWords at h
  split_ifs at h with h3
  have t1 : (unpackWord q.2 0).toNat % 256 ≠ 231 := by omega
  have t2 : (unpackWord q.2 0).toNat % 256 ≠ 1 := by omega
  refine ⟨(unpackWord q.2 0).toNat / 4096 % 16 % 4, ?_⟩
  simp [classifyWords, h3.1]

/-- The judge-draw address with the owner-block reading at layer 0: the leaf digit is
`(w0 >> 12) % 512` (bits 48, 49 of word 0 carry the high label bits in `Wire.upper .offer`)
and the position is that digit plus `512 · w1`. Layers 1–3 as `OfferClass.judgeAddr`. -/
def judgeAddr2752 (o : OfferClass.Offer) : Option Addr :=
  if o.layer = 0 then posAddr (o.leaf % 512 + 512 * o.parent) else OfferClass.judgeAddr o

def offerAddr2752 (q : Query) : Option Addr := (offerOf q).bind judgeAddr2752

/-- `Wire.upper .offer` for any labels (129-bit included): tag 4, layer field 0, and the
position recovered as `(w0 / 2^12) % 512 + 512 · w1`. -/
theorem place_offer (p : Place) (x y : Uniform2754.Calls.Wire.Label) :
    Uniform2754.Calls.Wire.header p x y .offer % 256 = 4 ∧
    Uniform2754.Calls.Wire.header p x y .offer / 256 % 16 = 0 ∧
    Uniform2754.Calls.Wire.header p x y .offer / 2 ^ 12 % 512 +
      512 * Uniform2754.Calls.Wire.second p .offer = p.val := by
  have hp := p.isLt
  have h1 := (hi x).isLt; have h2 := (hi y).isLt
  simp only [Uniform2754.Calls.Wire.header, Uniform2754.Calls.Wire.second]
  omega

/-- `Wire.upper (.merge h i)`: word 1 is the position. -/
theorem place_merge (p : Place) (h : Fin 5) (i : Fin 32) :
    Uniform2754.Calls.Wire.second p (.merge h i) = p.val := rfl

/-- Ring packets: word 0 over 256 is the position. -/
theorem place_ring (r : Uniform2754.Calls.Wire.Ring) : r.packet % 2 ^ 64 / 256 = r.p.val := by
  have hp := r.p.isLt
  unfold Uniform2754.Calls.Wire.Ring.packet
  omega

/-- Owner-root packets: word 1 mod 2^48 is the position. -/
theorem place_root (r : Uniform2754.Calls.Wire.Root) :
    r.packet / 2 ^ 64 % 2 ^ 64 % 2 ^ 48 = r.p.val := by
  have hp := r.p.isLt; have ho := r.owner.isLt
  have h1 := (hi r.x).isLt; have h2 := (hi r.y).isLt
  have h3 := (lo r.x).isLt; have h4 := (lo r.y).isLt
  unfold Uniform2754.Calls.Wire.Root.packet
  omega

/-- HT tips and joins at the kind level (the body of `MaskLayout.htAddr`). -/
def htOfKind : PacketKind → Option Addr
  | .htLeafFirst l n _ => treeAddr l n
  | .htLeafAgain l n _ => treeAddr l n
  | .htMerkle l n _ _ _ => treeAddr l n
  | _ => none

/-- The classification of a query of kind `k`: HT tips and joins, then judge draws, then owner
packets. -/
def kindRow (k : PacketKind) (q : Query) : Option Addr :=
  (htOfKind k).orElse fun _ => (offerAddr2752 q).orElse fun _ => (placeOf k q).bind posAddr

def row2752 (q : Query) : Option Addr := kindRow (classifyQuery q) q

theorem placeOf_G {k : PacketKind} (h : inG k) (q : Query) : placeOf k q = none := by
  cases k <;> simp_all [inG, placeOf]

theorem htOfKind_G {k : PacketKind} (h : inG k) : htOfKind k = none := by
  cases k <;> simp_all [inG, htOfKind, treeAddr]

set_option linter.constructorNameAsVariable false in
theorem hG : ∀ q ∈ G2752, row2752 q = none := by
  intro q hq
  rw [G2752, Set.mem_setOf_eq] at hq
  unfold row2752
  generalize hk : classifyQuery q = k at hq ⊢
  have ho : offerAddr2752 q = none := by
    cases e : offerOf q with
    | none => simp only [offerAddr2752, e, Option.bind_none]
    | some o =>
      obtain ⟨n, hn⟩ := offerOf_class e
      rw [hk] at hn
      subst hn
      exact hq.elim
  unfold kindRow
  rw [htOfKind_G hq, ho, placeOf_G hq q]
  rfl

def classes2752 : Classes := ⟨row2752, G2752, hG⟩

/-- The concrete Layout of FailureScope §2.2 on any domain D. -/
def layout2752 (D : Finset Query) : Uniform2752.Reuse.Mask.Layout D := classes2752.layout D

end
end Alias29.U2752.MaskClasses
