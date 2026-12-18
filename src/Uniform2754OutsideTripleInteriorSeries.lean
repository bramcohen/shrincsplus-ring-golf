import Uniform2754OutsideTripleOwnerWide
import Uniform2754OutsideTripleInteriorGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 22000
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {T : List ℕ}

def marks (j : ℕ) (L : History n) : List (Mark n) :=
  L.map fun z => ⟨j,z.2,z.1.1,z.1.2⟩

theorem holdsMarks (j : ℕ) (L : History n) (a : Bucket n) :
    holds k r (marks j L) a ↔ realizes k j r L a := by
  simp only [holds,marks,List.forall_mem_map,realizes]

theorem costMarks (j : ℕ) (L : History n) (a : Bucket n) :
    cost k r (marks j L) a = if realizes k j r L a then taken k r a else 0 := by
  unfold cost taken
  rw [holdsMarks]
  by_cases h : realizes k j r L a
  · rw [if_pos h,and_iff_left h]
  rw [if_neg h]
  simp [Masks.ind,h]

theorem marksOK (pre : ∀ t∈T,t<j) (hj : j ≤ 27) {S : Finset (Fin n)} {L : History n}
    (ok : Available S L) :
    ∀ m∈marks j L,m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u := by
  have all : ∀ z∈L,z.1 ∈ tokens := by
    induction ok with
    | start => simp
    | add _ _ u ih => exact List.forall_mem_cons.mpr ⟨u,ih⟩
  intro m hm
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  obtain ⟨lo,hi⟩ := (mem_tokens _).mp (all z hz)
  exact ⟨hi,show j+z.1.1 ≤ 43 by omega,pre⟩

def seriesWeight (k : Fin 3) (j : ℕ) (r : Ticket) (T : List ℕ) (a : Bucket n) :=
  if deepAt j k n a r ∧ ∀ t∈T, repair t k n a r then taken k r a else 0

theorem seriesBase (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    mass (seriesWeight k j r T) (realizes k j r L) ≤
      (1/512)^T.length * mass (taken k r) (realizes k j r L) := by
  have h := wide (k:=k) (r:=r) T sorted pre hj hn (marks j L) (marksOK pre hj ok)
  unfold mass at *
  simp only [costMarks] at h
  apply le_trans _ h
  apply sum_le_sum
  intro a _
  unfold seriesWeight
  by_cases u : realizes k j r L a <;>
      by_cases v : deepAt j k n a r ∧ ∀ t∈T, repair t k n a r <;>
        simp only [u,v,if_true,if_false,ite_self,le_refl]

def seriesBudget {rate : ℕ → Token → ℚ}
    (P : InteriorBudget (n:=n) k j r (taken k r) rate)
    (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j) (hj : j≤27) (hn : n≤28) :
    InteriorBudget (n:=n) k j r (seriesWeight k j r T) rate where
  C L := (1/512)^T.length * P.C L
  base ok := (seriesBase sorted pre hj hn ok).trans
    (mul_le_mul_of_nonneg_left (P.base ok) (by positivity))
  row ok e he := by
    rw [←mul_sum,mul_left_comm (rate _ _)]
    exact mul_le_mul_of_nonneg_left (P.row ok e he) (by positivity)

/-- The full residual marker tree is charged once. The multiplicative
price for earlier immediate repairs is independent of its terminal history. -/
theorem seriesBill {rate : ℕ → Token → ℚ}
    (P : InteriorBudget (n:=n) k j r (taken k r) rate) (D : InteriorTable n rate)
    (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j) (hj : j≤27) (hn : n≤28) :
    (∑ a : Bucket n, Masks.ind (rest j k n a r ∧ ∀ t∈T,repair t k n a r)) ≤
      (1/512)^T.length * (D.price 0 0 0 * P.C []) := by
  have lim := interiorBill (seriesBudget P sorted pre hj hn) D (by omega) hn
    (fun _ => ite_nonneg (Window.indNN _) le_rfl)
  rw [mul_left_comm]
  apply le_trans _ lim
  apply sum_le_sum
  intro a _
  unfold seriesWeight taken Masks.ind
  by_cases h : rest j k n a r
  · have paid := (serves_iff k r a).mpr h.1.1.2
    simp only [h,true_and,h.1,paid,if_true,le_refl]
  simp only [h,false_and,if_false,le_refl]

#print axioms seriesBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
