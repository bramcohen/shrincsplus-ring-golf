import Uniform2754ColumnChild
import Uniform2754QueryNodeAt

/-! UNTESTED. The Boolean node reader `nodeAt` on a legal column site query: position 0 tests the left child and
position 1 the right child, exactly. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Site

/-- UNTESTED. The top bit of a node, as a number. -/
theorem nodeHiBit_toNat (y : Node) : nodeHiBit y = y.toNat / 2 ^ 128 := by
  have hy := y.isLt
  unfold nodeHiBit
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : y.toNat / 2 ^ 128 % 2 = 1 <;> simp [e] <;> omega

theorem query_word_site (x : Site) {j : Nat} (hj : j < 8) : unpackWord x.query.2 j = x.words j := by
  unfold query
  rw [query_word 1 (by decide) _ hj]

theorem query_word0_toNat {x : Site} (h : x.ok) : (unpackWord x.query.2 0).toNat = x.tag := by
  rw [query_word_site x (by decide)]
  simp only [words, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (tag_fields h).1

/-- UNTESTED. Position 0 of the reader tests the left child. -/
theorem nodeAt_left {x : Site} (h : x.ok) (y : Node) : nodeAt x.query 0 y = true ↔ x.a = y := by
  rw [left_iff h y, ← nodeHiBit_toNat]
  have b : ((unpackWord x.query.2 0).toNat >>> 40) / 2 ^ 0 % 2 = x.tag / 2 ^ 40 % 2 := by
    rw [query_word0_toNat h, Nat.shiftRight_eq_div_pow]
    omega
  simp only [nodeAt, Bool.and_eq_true, beq_iff_eq, b, query_word_site x (j := 2 + 2 * 0) (by decide),
    query_word_site x (j := 3 + 2 * 0) (by decide)]
  exact ⟨fun ⟨⟨p, q⟩, r⟩ => ⟨r, p, q⟩, fun ⟨r, p, q⟩ => ⟨⟨p, q⟩, r⟩⟩

/-- UNTESTED. Position 1 of the reader tests the right child. -/
theorem nodeAt_right {x : Site} (h : x.ok) (y : Node) : nodeAt x.query 1 y = true ↔ x.b = y := by
  rw [right_iff h y, ← nodeHiBit_toNat]
  have b : ((unpackWord x.query.2 0).toNat >>> 40) / 2 ^ 1 % 2 = x.tag / 2 ^ 41 % 2 := by
    rw [query_word0_toNat h, Nat.shiftRight_eq_div_pow]
    omega
  simp only [nodeAt, Bool.and_eq_true, beq_iff_eq, b, query_word_site x (j := 2 + 2 * 1) (by decide),
    query_word_site x (j := 3 + 2 * 1) (by decide)]
  exact ⟨fun ⟨⟨p, q⟩, r⟩ => ⟨r, p, q⟩, fun ⟨r, p, q⟩ => ⟨⟨p, q⟩, r⟩⟩

#print axioms nodeHiBit_toNat
#print axioms nodeAt_left
#print axioms nodeAt_right
end Site
end
end Alias29.Shortage
