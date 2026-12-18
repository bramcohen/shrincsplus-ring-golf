import Uniform2754OutsideTripleInteriorSeries
import Uniform2754OutsideTripleInteriorWeighted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 22000
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {T : List ℕ}

theorem mixBillAt (ρ : ℚ) (hr : 0 ≤ ρ) {rate : ℕ → Token → ℚ} (W : Bucket n → ℚ) (nn : ∀ a, 0 ≤ W a)
    (P : InteriorBudget k j r (fun a => W a * taken k r a) rate) (D : InteriorTable n rate)
    (cap : ∀ L : List (Mark n), (∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) →
      mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
        ρ * ∑ a, weightedCost k r W L a)
    (pre : ∀ t∈T,t<j) (hj : j≤27) (hn : n≤28) :
    mass W (fun a => rest j k n a r ∧ ∀ t∈T,repair t k n a r) ≤
      ρ * (D.price 0 0 0 * P.C []) := by
  let V := fun a => W a * seriesWeight k j r T a
  have base {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
      mass V (realizes k j r L) ≤ ρ * P.C L := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.base ok) hr)
    have h := cap (marks j L) (marksOK pre hj ok)
    unfold mass at *
    simp only [weightedCost,costMarks,mul_ite,mul_zero] at h
    apply le_trans _ h
    apply sum_le_sum
    intro a _
    unfold V seriesWeight
    by_cases u : realizes k j r L a <;>
      by_cases v : deepAt j k n a r ∧ ∀ t∈T, repair t k n a r <;>
        simp only [u,v,if_true,if_false,ite_self,mul_ite,mul_zero,le_refl]
  let Q : InteriorBudget k j r V rate :=
    { C := fun L => ρ * P.C L
      base := fun ok => base ok
      row := by
        intro S L ok e he
        rw [←mul_sum,mul_left_comm (rate _ _)]
        exact mul_le_mul_of_nonneg_left (P.row ok e he) hr }
  have vn (a) : 0 ≤ V a := mul_nonneg (nn a) (ite_nonneg (Window.indNN _) le_rfl)
  have lim := interiorBill Q D (by omega) hn vn
  rw [mul_left_comm]
  apply le_trans _ lim
  apply sum_le_sum
  intro a _
  unfold V seriesWeight taken Masks.ind
  by_cases h : rest j k n a r
  · have paid := (serves_iff k r a).mpr h.1.1.2
    simp only [h,true_and,h.1,paid,if_true,mul_ite,mul_zero,mul_one,le_refl]
  simp only [h,false_and,if_false,le_refl]

theorem mixBill {rate : ℕ → Token → ℚ} (W : Bucket n → ℚ) (nn : ∀ a, 0 ≤ W a)
    (P : InteriorBudget k j r (fun a => W a * taken k r a) rate) (D : InteriorTable n rate)
    (cap : ∀ L : List (Mark n), (∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) →
      mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
        (1/512)^T.length * ∑ a, weightedCost k r W L a)
    (pre : ∀ t∈T,t<j) (hj : j≤27) (hn : n≤28) :
    mass W (fun a => rest j k n a r ∧ ∀ t∈T,repair t k n a r) ≤
      (1/512)^T.length * (D.price 0 0 0 * P.C []) :=
  mixBillAt _ (by positivity) W nn P D cap pre hj hn

#print axioms mixBillAt
#print axioms mixBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
