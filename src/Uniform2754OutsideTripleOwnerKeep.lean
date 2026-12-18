import Uniform2754OutsideTripleOwnerPrefixCost
import Uniform2754OutsideTripleOwnerTail
import Uniform2754OutsideTripleOwnerValidity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Keep
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {n j m : ℕ} {k : Fin 3} {r : Ticket}

theorem saved (s : Sheet n j) (P : Bucket n → Prop) (h : ∀ a,P a → deepAt j k n a r) (m : ℕ) :
    mass (s.D.weight k r) (fun a => P a ∧ ∀ t∈s.T,repair t k n a r) =
    mass (fun a => s.D.weight k r a * Owner.suffix k m r a)
      (fun a => P a ∧ ∀ t∈s.T,repair t k n a r) := by
  apply sum_congr rfl
  intro a _
  split
  · rename_i u
    simp only [Owner.kept (m:=m) (h a u.1),mul_one]
  rfl

theorem after (s : Sheet n j) (endp : m ≤ 44) :
    s.D.After m k r (fun a => s.D.weight k r a * Owner.suffix k m r a) :=
  s.D.afterMul endp (s.D.supported k r) _ (fun _ => indNN _) Owner.suffixStable

theorem order (s : Sheet n j) (hj : j≤27) (hn : n≤28) (v : Names n) :
    mass (s.D.weight k r) (fun a => pins j k a r v ∧ ∀ t∈s.T,repair t k n a r) ≤
      s.D.factor s.T * ∑ a,s.D.weight k r a * (Owner.suffix k (j+10) r a * booked k j r v a) := by
  have ok (m) (hm : m ∈ three j v) : m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈s.T,t < m.u := by
    obtain ⟨h,e⟩ := admissible v hj m hm
    rw [e]
    exact ⟨h.2.1,by have := h.1;omega,s.pre⟩
  have endp : j+10 ≤ 44 := by omega
  have b := s.D.tailBound le_rfl endp (after (k:=k) (r:=r) s endp)
    s.T s.sorted s.pre hj hn (three j v) ok
  rw [saved s (fun a => pins j k a r v) (fun _ e => e.1.1) (j+10)]
  refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (s.D.factorNN _)))
  · apply sum_le_sum
    intro a _
    split
    · rename_i e
      rw [if_pos (And.intro e.1.1.1 e.2),weightedCost,fromPins hj e.1,mul_one]
    split
    · exact mul_nonneg ((after s endp).nn _) (indNN _)
    exact le_rfl
  intro a _
  rw [weightedCost,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (belowBooked v a) (after s endp |>.nn a)

theorem orderSum (hj : j≤27) (hn : n≤28) (v : Names n) :
    (∑ a,Masks.ind (pins j k a r v)) ≤
      ∑ a,multiplier j k r a * (Owner.suffix k (j+10) r a * booked k j r v a) := by
  obtain ⟨C,ok,tight⟩ := tightBook (n:=n) k r hj
  refine (collectSheets ok _ (fun _ e => e.1.1)).trans ((sum_le_sum fun s _ =>
    order s hj hn v).trans ?_)
  exact priceSum tight _ fun _ => mul_nonneg (indNN _) (indNN _)

#print axioms orderSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Keep
