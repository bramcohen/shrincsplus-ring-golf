import Uniform2754ColumnSiteEq
import Uniform2754ColumnNodeAt
import Uniform2754QuerySite

/-! UNTESTED. The executable column guard: compare the masked site of the query with that of an expected legal
site, then read both children with `nodeAt`. On a legal site query it succeeds exactly when the level, index and
count are the expected ones and the children are the nominated nodes. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Site

/-- UNTESTED. Masked site check against an expected site, then both child reads. -/
def guard (q : Query) (e : Site) (a b : Node) : Bool :=
  querySite q == querySite e.query && nodeAt q 0 a && nodeAt q 1 b

theorem querySite_query (x : Site) : querySite x.query = (x.words 0).toNat % 2 ^ 40 := by
  unfold querySite
  rw [query_word_site x (by decide)]

/-- UNTESTED. On legal sites the guard succeeds iff the coordinates agree and the children are `a` and `b`. -/
theorem guard_iff {x e : Site} (hx : x.ok) (he : e.ok) (a b : Node) :
    guard x.query e a b = true ↔ ((x.k = e.k ∧ x.i = e.i ∧ x.n = e.n) ∧ x.a = a ∧ x.b = b) := by
  simp only [guard, Bool.and_eq_true, beq_iff_eq, querySite_query, word0_low40_iff hx he, nodeAt_left hx,
    nodeAt_right hx, and_assoc]

#print axioms guard_iff
end Site
end
end Alias29.Shortage
