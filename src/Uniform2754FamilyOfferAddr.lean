import Uniform2754FamilyOfferRead

/-! UNTESTED. Two legal top offers have the same masked site and tree word exactly when layer, tree and leaf agree,
whatever their children are. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Offer

/-- UNTESTED. Word 1 of a legal offer query is its tree. -/
theorem word1 {x : Offer} (h : x.ok) : (unpackWord x.query.2 1).toNat = x.tree := by
  rw [word x (by decide)]
  simp only [if_neg (by decide : (1 : Nat) ≠ 0), if_pos rfl, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h.2.1

/-- UNTESTED. Same masked site and tree word iff same layer, tree and leaf. -/
theorem addr_iff {x y : Offer} (hx : x.ok) (hy : y.ok) :
    (querySite x.query = querySite y.query ∧ (unpackWord x.query.2 1).toNat = (unpackWord y.query.2 1).toNat) ↔
      (x.l = y.l ∧ x.tree = y.tree ∧ x.leaf = y.leaf) := by
  rw [querySite_eq hx, querySite_eq hy, word1 hx, word1 hy]
  unfold ok at hx hy
  constructor
  · rintro ⟨e, t⟩
    exact ⟨by omega, t, by omega⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by rw [a, c], b⟩

#print axioms word1
#print axioms addr_iff
end Offer
end
end Alias29.Shortage.Keys.Family
