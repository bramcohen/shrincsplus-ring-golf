import Uniform2754OutsideTripleOwnerWide
import Uniform2754OutsideTripleOwnerSingle
import Uniform2754OutsideTripleInteriorMark
import Uniform2754OutsideTripleOwnerPins
import Uniform2754OutsideTripleInteriorCascade
import Uniform2754OutsideTripleOverlapPeel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Paths Window Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000
variable {n j : ℕ} {k : Fin 3} {r : Ticket}

def selected (j : ℕ) (k : Fin 3) (v : Names n) (T : List ℕ) (a : Bucket n) (r : Ticket) :=
  pins j k a r v ∧ ∀ t∈T,repair t k n a r

theorem selectedMean (T : List ℕ) (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (v : Names n) (r : Ticket) :
    (avg fun a => Masks.ind (selected j k v T a r)) ≤
      (1/512)^T.length * avg (booked k j r v) := by
  have ok (m) (hm : m ∈ three j v) : m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T,t < m.u := by
    obtain ⟨h,e⟩ := admissible v hj m hm
    rw [e]
    exact ⟨h.2.1,by have := h.1; omega,pre⟩
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ ((wide (k:=k) (r:=r) T sorted pre hj hn (three j v) ok).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => belowBooked v a) (by positivity)))
  unfold mass
  apply sum_le_sum
  intro a _
  unfold Masks.ind
  split
  · rename_i e
    rw [if_pos (And.intro e.1.1.1 e.2),fromPins hj e.1]
  split
  · exact indNN _
  exact le_rfl

theorem selectedCost (T : List ℕ) (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (v : Names n) (k : Fin 3) :
    (avg fun a => Load.unitCap k * avg (fun r => Masks.ind (selected j k v T a r))) ≤
      Load.unitCap k * (Returns.coarse j k v.1 * (1/512)^T.length) *
      (2050/2048)^3 * guardOnly n := by
  have b (r : Ticket) : (avg fun a => Masks.ind (selected j k v T a r)) ≤
      ((1/512)^T.length * guardFactor k j v.1) * avg (fun a => Masks.ind (guardEvent k n a r)) := by
    rw [mul_assoc]
    exact (selectedMean T sorted pre hj hn v r).trans (mul_le_mul_of_nonneg_left
      (bookedBound k j r v hj) (by positivity))
  have h : (avg fun a => Load.unitCap k * avg (fun r => Masks.ind (selected j k v T a r))) ≤
      ((1/512)^T.length * guardFactor k j v.1) * occurrenceCost guardEvent k n := by
    rw [occurrenceCost,avgTimes,avgTimes (Load.unitCap k)
      (fun a => avg (fun r => Masks.ind (guardEvent k n a r))),
      mul_left_comm ((1/512)^T.length * guardFactor k j v.1),Paired.swapAvg,Paired.swapAvg
        (fun a r => Masks.ind (guardEvent k n a r)),←avgTimes ((1/512)^T.length * guardFactor k j v.1)]
    exact mul_le_mul_of_nonneg_left (avgMono b) (Load.capPos _)
  have nn : 0 ≤ ((1/512)^T.length * guardFactor k j v.1) := by
    unfold guardFactor Returns.coarse marginal
    positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (pureGuard k n) nn).trans_eq ?_)
  unfold guardFactor
  ring

#print axioms selectedCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
