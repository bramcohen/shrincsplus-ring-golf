import Uniform2754IncompleteD1GroupedNodes
import Uniform2754IncompleteD1Bill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

variable {t q m : ℕ}

abbrev Allowed (t : ℕ) :=
  {r : _root_.Uniform2754.IncompleteRows.Route // _root_.Uniform2754.IncompleteRows.Route.allowed t r}

def wholeLevel (q L c b : ℕ) (route : Allowed t) : Term t :=
  ⟨route.val,route.property,wholeMarks q t L c b⟩

theorem groupedDot (A : Row t) (L c b : ℕ) (route : Allowed t)
    (pos : 0 < c) (hb : b ≤ Secondary.height t L) :
    trim * ∑ j ∈ range b, A.dot q (exactLevel q L c (j+1) route) ≤
      A.dot q (wholeLevel q L c b route) := by
  simp only [Row.dot,exactLevel,wholeLevel]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro r _
  rw [←mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (groupedNodes _ _ _ _ _ _ pos hb) zero_le

theorem Bill.groupedMarker (p : Bill t q m) (M : ℕ → ℚ≥0) (L c b : ℕ) (route : Allowed t)
    (pos : 0 < c) (hb : Secondary.height t L = b+1)
    (same : ∀ j < b, p.path L c (j+1) = route) :
    trim * p.marker M L c ≤
      (p.plan.row M).dot q (wholeLevel q L c b route) +
      trim * (p.plan.row M).dot q (exactLevel q L c (b+1) (p.path L c (b+1))) := by
  rw [marker,Plan.levels,List.map_ofFn,List.sum_ofFn]
  let A := p.plan.row M
  let F (j : ℕ) := A.dot q (exactLevel q L c (j+1) (p.path L c (j+1)))
  change trim * ∑ i : Fin (Secondary.height t L), F i.val ≤ _
  rw [Fin.sum_univ_eq_sum_range F,hb,sum_range_succ,mul_add]
  refine add_le_add ?_ le_rfl
  have e : ∑ j ∈ range b, F j = ∑ j ∈ range b, A.dot q (exactLevel q L c (j+1) route) := by
    apply sum_congr rfl
    intro j hj
    unfold F
    rw [same j (mem_range.mp hj)]
  rw [e]
  exact groupedDot A L c b route pos (by omega)

#print axioms Bill.groupedMarker
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
