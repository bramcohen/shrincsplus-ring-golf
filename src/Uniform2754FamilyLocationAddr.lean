import Uniform2754FamilyLocationRead
import Uniform2754PackHdrWord1

/-! UNTESTED. Two legal family locations have the same masked site and the same tree word exactly when kind, layer,
index, height, count and tree agree, whatever their children are. -/
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Location

/-- UNTESTED. Word 1 of a legal location query is its tree. -/
theorem word1 {x : Location} (h : x.ok) : (unpackWord x.query.2 1).toNat = x.tree :=
  wireCircuit_word1 1 (by decide) x.kind x.l x.tree x.idx x.height x.n [x.a, x.b] h.2.2.1

/-- UNTESTED. Same masked site and tree word iff same address fields. -/
theorem addr_iff {x y : Location} (hx : x.ok) (hy : y.ok) :
    (querySite x.query = querySite y.query ∧ (unpackWord x.query.2 1).toNat = (unpackWord y.query.2 1).toNat) ↔
      (x.kind = y.kind ∧ x.l = y.l ∧ x.idx = y.idx ∧ x.height = y.height ∧ x.n = y.n ∧ x.tree = y.tree) := by
  rw [querySite_eq hx, querySite_eq hy, word1 hx, word1 hy]
  unfold ok at hx hy
  constructor
  · rintro ⟨e, t⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, t⟩
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨by rw [a, b, c, d, e], f⟩

#print axioms word1
#print axioms addr_iff
end Location
end
end Alias29.Shortage.Keys.Family
