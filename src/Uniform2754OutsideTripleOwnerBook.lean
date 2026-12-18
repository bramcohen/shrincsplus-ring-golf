import Uniform2754OutsideTripleOwnerMulti
import Uniform2754OutsideTripleOwnerWeight
import Uniform2754OutsideTripleOwnerCascade
import Uniform2754OutsideTripleInteriorMix
import Uniform2754OutsideTripleOverlapCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000

structure Sheet (n j : ℕ) where
  D : Traffic n
  T : List ℕ
  sorted : T.Pairwise (· > ·)
  pre : ∀ t∈T,t<j
  complete : ∀ t<j, t∈T ∨ ∃ i,t∈D.times i

variable {n j : ℕ} {k : Fin 3} {r : Ticket}

def covers (k : Fin 3) (r : Ticket) (C : Finset (Sheet n j)) :=
  ∀ a, deepAt j k n a r → ∃ s ∈ C, s.D.along k r a ∧ ∀ t∈s.T, repair t k n a r

theorem finiteBook (k : Fin 3) (r : Ticket) (hj : j≤27) :
    ∃ C : Finset (Sheet n j), covers k r C := by
  let X := {a : Bucket n // deepAt j k n a r}
  have one (x : X) : ∃ s : Sheet n j,s.D.along k r x.val ∧ ∀ t∈s.T,repair t k n x.val r := by
    obtain ⟨D,T,h,u,v,w,l,d⟩ := Traffic.cover hj x.property
    exact ⟨⟨D,T,h,u,w⟩,⟨l,d⟩,v⟩
  choose f ok using one
  refine ⟨univ.image f,?_⟩
  intro a ha
  exact ⟨f ⟨a,ha⟩,mem_image_of_mem f (mem_univ _),ok ⟨a,ha⟩⟩

theorem collectSheets {C : Finset (Sheet n j)} (ok : covers k r C)
    (P : Bucket n → Prop) (h : ∀ a, P a → deepAt j k n a r) :
    (∑ a, Masks.ind (P a)) ≤ ∑ s ∈ C,
      mass (s.D.weight k r) (fun a => P a ∧ ∀ t∈s.T, repair t k n a r) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have nn (s : Sheet n j) (_ : s ∈ C) : 0 ≤ @ite ℚ (P a ∧ ∀ t∈s.T,repair t k n a r)
      (Classical.propDecidable _) (s.D.weight k r a) 0 := by split; exact indNN _; exact le_rfl
  by_cases p : P a
  · obtain ⟨s,hs,u,v⟩ := ok a (h a p)
    refine le_trans ?_ (single_le_sum nn hs)
    rw [if_pos ⟨p,v⟩,Traffic.weight,Masks.ind,Masks.ind,if_pos p,if_pos u]
  rw [Masks.ind,if_neg p]
  exact sum_nonneg nn

namespace Sheet
variable (s : Sheet n j)

def orderPrice (k : Fin 3) (r : Ticket) (v : Names n) :=
  s.D.factor s.T * ∑ a,s.D.weight k r a * booked k j r v a

theorem order (hj : j≤27) (hn : n≤28) (v : Names n) :
    mass (s.D.weight k r) (fun a => pins j k a r v ∧ ∀ t∈s.T,repair t k n a r) ≤
      s.orderPrice k r v := by
  have ok (m) (hm : m ∈ three j v) : m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈s.T,t < m.u := by
    obtain ⟨h,e⟩ := admissible v hj m hm
    rw [e]
    exact ⟨h.2.1,by have := h.1;omega,s.pre⟩
  have b := s.D.bound (s.D.supported k r) s.T s.sorted s.pre hj hn (three j v) ok
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (belowBooked v a)
      (s.D.supported k r |>.nn a)) (s.D.factorNN _)))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i e
    rw [if_pos (And.intro e.1.1.1 e.2),weightedCost,fromPins hj e.1,mul_one]
  split
  · exact mul_nonneg (s.D.supported k r |>.nn a) (indNN _)
  exact le_rfl

structure Quote (k : Fin 3) (r : Ticket) where
  rate : ℕ → Token → ℚ
  budget : InteriorBudget k j r (fun a => s.D.weight k r a * taken k r a) rate
  table : InteriorTable n rate

def Quote.price {s : Sheet n j} (Q : s.Quote k r) :=
  s.D.factor s.T * (Q.table.price 0 0 0 * Q.budget.C [])

theorem residual (hj : j≤27) (hn : n≤28) (Q : s.Quote k r) :
    mass (s.D.weight k r) (fun a => rest j k n a r ∧ ∀ t∈s.T,repair t k n a r) ≤ Q.price :=
  mixBillAt _ (s.D.factorNN s.T) _ (s.D.supported k r).nn Q.budget Q.table
    (s.D.bound (s.D.supported k r) s.T s.sorted s.pre hj hn) s.pre hj hn

end Sheet

theorem orders {C : Finset (Sheet n j)} (ok : covers k r C)
    (hj : j≤27) (hn : n≤28) (v : Names n) :
    (∑ a,Masks.ind (pins j k a r v)) ≤ ∑ s∈C,s.orderPrice k r v :=
  (collectSheets ok _ (fun _ e => e.1.1)).trans (sum_le_sum fun s _ => s.order hj hn v)

theorem residuals {C : Finset (Sheet n j)} (ok : covers k r C)
    (hj : j≤27) (hn : n≤28) (Q : ∀ s ∈ C, s.Quote k r) :
    (∑ a,Masks.ind (rest j k n a r)) ≤ ∑ s∈C.attach,(Q s.val s.property).price := by
  refine (collectSheets ok _ (fun _ e => e.1)).trans ?_
  rw [← sum_attach]
  exact sum_le_sum fun s _ => s.val.residual hj hn (Q s.val s.property)

#print axioms orders
#print axioms residuals
#print axioms finiteBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
