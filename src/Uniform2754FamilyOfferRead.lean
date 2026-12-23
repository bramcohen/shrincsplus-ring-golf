import Alias29ColumnFamilyTopWire
import Uniform2754QuerySite
import Uniform2754ColumnNodeAt

/-! UNTESTED. The top offer query keeps its child flags at bits 48 and 49, above the masked site: the masked site of
a legal offer is its kind, layer and leaf fields. Its children are read with their own flag bits 48+i and payload
words 2+2i, 3+2i, not with the 40+i reader. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Offer

/-- UNTESTED. The masked site of a legal offer drops both flags. -/
theorem querySite_eq {x : Offer} (h : x.ok) : querySite x.query = 4 + x.l * 256 + x.leaf * 4096 := by
  have a := x.a.isLt
  have b := x.b.isLt
  unfold querySite
  rw [header h, tag]
  unfold ok at h
  omega

/-- UNTESTED. Node reader with the offer flag bits 48+i. -/
def nodeAt48 (q : Query) (i : Nat) (y : Node) : Bool :=
  unpackWord q.2 (2 + 2 * i) == nodeLo0 y && unpackWord q.2 (3 + 2 * i) == nodeLo1 y &&
    (((unpackWord q.2 0).toNat >>> 48) / 2 ^ i) % 2 == nodeHiBit y

theorem word (x : Offer) {j : Nat} (hj : j < 8) :
    unpackWord x.query.2 j = (if j = 0 then BitVec.ofNat 64 (Sr.TAG_H_WOTS + (x.l % 16) * 2 ^ 8 +
      (x.leaf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit x.a * 2 ^ 48 + nodeHiBit x.b * 2 ^ 49)
      else if j = 1 then BitVec.ofNat 64 x.tree else if j = 2 then nodeLo0 x.a else if j = 3 then nodeLo1 x.a
      else if j = 4 then nodeLo0 x.b else if j = 5 then nodeLo1 x.b else 0) := by
  rw [query, Sr.wireHWots, query_word 1 (by decide) _ hj]

/-- UNTESTED. Position 0 of the offer reader tests the left child. -/
theorem nodeAt48_left {x : Offer} (h : x.ok) (y : Node) : nodeAt48 x.query 0 y = true ↔ x.a = y := by
  have a := x.a.isLt
  have b := x.b.isLt
  have w0 : ((unpackWord x.query.2 0).toNat >>> 48) / 2 ^ 0 % 2 = nodeHiBit x.a := by
    rw [header h, Nat.shiftRight_eq_div_pow, Alias29.Shortage.Site.nodeHiBit_toNat, tag]
    unfold ok at h
    omega
  have w2 : unpackWord x.query.2 (2 + 2 * 0) = nodeLo0 x.a := by rw [word x (j := 2 + 2 * 0) (by decide)]; rfl
  have w3 : unpackWord x.query.2 (3 + 2 * 0) = nodeLo1 x.a := by rw [word x (j := 3 + 2 * 0) (by decide)]; rfl
  unfold nodeAt48
  rw [w0, w2, w3]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨p, q⟩, r⟩
    exact Alias29.Shortage.Site.limbs
      (by rw [← Alias29.Shortage.Site.nodeHiBit_toNat, ← Alias29.Shortage.Site.nodeHiBit_toNat]; exact r) p q
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- UNTESTED. Position 1 of the offer reader tests the right child. -/
theorem nodeAt48_right {x : Offer} (h : x.ok) (y : Node) : nodeAt48 x.query 1 y = true ↔ x.b = y := by
  have a := x.a.isLt
  have b := x.b.isLt
  have w0 : ((unpackWord x.query.2 0).toNat >>> 48) / 2 ^ 1 % 2 = nodeHiBit x.b := by
    rw [header h, Nat.shiftRight_eq_div_pow, Alias29.Shortage.Site.nodeHiBit_toNat, tag]
    unfold ok at h
    omega
  have w2 : unpackWord x.query.2 (2 + 2 * 1) = nodeLo0 x.b := by rw [word x (j := 2 + 2 * 1) (by decide)]; rfl
  have w3 : unpackWord x.query.2 (3 + 2 * 1) = nodeLo1 x.b := by rw [word x (j := 3 + 2 * 1) (by decide)]; rfl
  unfold nodeAt48
  rw [w0, w2, w3]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨p, q⟩, r⟩
    exact Alias29.Shortage.Site.limbs
      (by rw [← Alias29.Shortage.Site.nodeHiBit_toNat, ← Alias29.Shortage.Site.nodeHiBit_toNat]; exact r) p q
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, rfl⟩

#print axioms querySite_eq
#print axioms nodeAt48_left
#print axioms nodeAt48_right
end Offer
end
end Alias29.Shortage.Keys.Family
