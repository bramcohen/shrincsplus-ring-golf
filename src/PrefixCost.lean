import Scheduled
namespace Short2755.Primary.Grid.Join.CoverageSplit
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
variable {U : ℕ}

def headKey (p : Pth U) := (p.1,p.2 0,p.2 1)

theorem sameHead (p q : Pth U) : Deep.before p q 2 ↔ headKey p = headKey q := by
  simp only [headKey,Prod.mk.injEq,Deep.before]
  refine ⟨fun h => ⟨h.1,h.2 0 (by decide),h.2 1 (by decide)⟩,
    fun h => ⟨h.1,?_⟩⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · exact h.2.1
  · exact h.2.2

def topCost (v : Pth U → ℚ) :=
  ∑ p, ∑ q ∈ univ.filter (fun q => ¬Deep.before p q 2), v p * v q

def grouped (v : Pth U → ℚ) :=
  ∑ k ∈ univ.image (@headKey U), (∑ q ∈ univ.filter (fun q => headKey q = k), v q)^2

theorem topIdentity (v : Pth U → ℚ) :
    topCost v = (∑ p, v p)^2 - grouped v := by
  let f := fun p => ∑ q ∈ univ.filter (fun q => Deep.before p q 2), v p * v q
  have eq : grouped v = ∑ p, f p := by
    rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem headKey hi) f]
    apply sum_congr rfl
    intro k _
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro p hp
    have e := (mem_filter.mp hp).2
    simp only [f,sameHead,e,mul_sum]
    simp only [eq_comm (a := k)]
  rw [eq,eq_sub_iff_add_eq,add_comm,topCost,← sum_add_distrib,sq,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  exact sum_filter_add_sum_filter_not _ _ _
#print axioms topIdentity

theorem directGrouped (v : Pth U → ℚ) :
    direct v = topCost v + (grouped v - ∑ p, v p ^ 2) := by
  rw [directEq,topIdentity]
  simp only [off,sum_sub_distrib,← mul_sum,← sum_mul,← sq]
  ring

def oldLight (l : Labelled) := fun k => lightPath (l.paths k).direct

def topBill (l : Labelled) :=
  l.entry.weight * (topCost (oldLight l) / (4*d .equal))

def otherBill (l : Labelled) :=
  let e := l.entry
  let v := oldLight l
  let u := fun k => lightPath (l.paths k).full
  e.weight * ((e.items.map fee).sum +
    (grouped v - (∑ p, v p ^ 2) + min (repairs v u) (spare e.paths) -
      relief (RepairPool.light (old e.paths))) / (4*d .equal) + e.residual)

theorem bill (l : Labelled) : detailed l = topBill l + otherBill l := by
  unfold detailed topBill otherBill oldLight
  dsimp only
  rw [directGrouped]
  ring

open Measure
def Plan.sumBill (a : Plan) (f : Labelled → ℚ) :=
  ∑ i, ∑ H, f (a.label i H)

theorem breakdown (a : Plan) : a.rows = a.sumBill topBill + a.sumBill otherBill := by
  simp only [Plan.rows,Plan.sumBill,bill,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_map_toList]

theorem payByWindow {w : Row} (hw : w ∈ tightTable) (a : Plan)
    (top rest : ℚ)
    (ht : a.sumBill topBill ≤ top * (part true w).m)
    (hr : a.sumBill otherBill + a.extra ≤ rest * (part true w).m)
    (fits : top + rest ≤ Flex.available w) :
    a.rows ≤ Flex.active w - a.extra := by
  rw [breakdown,le_sub_iff_add_le,add_assoc]
  apply (add_le_add ht hr).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right fits (targets w hw).1
#print axioms bill
#print axioms breakdown
#print axioms payByWindow
end
end Short2755.Primary.Grid.Join.CoverageSplit
