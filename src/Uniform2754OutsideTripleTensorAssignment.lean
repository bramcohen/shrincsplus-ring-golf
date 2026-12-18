import Uniform2754OutsideTripleTensor
import Uniform2754OutsideTripleHistoricalGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {n m : ℕ} (k : Fin 3) (r : Ticket) (P : Fin m → Ticket → Prop) (v : Fin m ↪ Fin n)
def duty (h : Fin n) (x : Ticket) :=
  if e : ∃ i,v i=h then P e.choose x else True
def debit (d : Fin m → ℚ) (h : Fin n) := if e : ∃ i,v i=h then d e.choose else 1
theorem debitProd (d : Fin m → ℚ) : (∏ h,debit v d h) = ∏ i,d i := by
  have e : (∏ h,debit v d h) = ∏ h ∈ univ.image v,debit v d h := by
    symm
    apply prod_subset (subset_univ _)
    intro h _ hh
    simp only [mem_image,mem_univ,true_and] at hh
    exact dif_neg hh
  rw [e,prod_image v.injective.injOn]
  apply prod_congr rfl
  intro i _
  have e : ∃ j,v j=v i := ⟨i,rfl⟩
  rw [debit,dif_pos e,v.injective e.choose_spec]

def serves (z : Fin n → Terminal) :=
  Guard (fun h => realize (z h).1 (z h).2) (Event.terminal k r)
theorem serves_iff (a : Bucket n) :
    serves k r (tag k ∘ a) ↔ guardEvent k n a r := by
  simp only [serves,Function.comp_apply,readTag,guardEvent,Function.comp_def]

def localCost (F : Ticket → Prop) (z : Terminal) :=
  avg fun x => if tag k x=z then Masks.ind (F x) else 0
def baseCost (z : Terminal) := avg fun x => if tag k x=z then (1:ℚ) else 0

theorem assignmentBound (d : Fin m → ℚ) (hd : ∀ i z,localCost k (P i) z ≤ d i * baseCost k z) :
    (avg fun a : Bucket n => Masks.ind (∀ i,P i (a (v i))) * Masks.ind (guardEvent k n a r)) ≤
      (∏ i,d i) * avg (fun a => Masks.ind (guardEvent k n a r)) := by
  have loc (h : Fin n) (z : Terminal) : localCost k (duty P v h) z ≤ debit v d h * baseCost k z := by
    by_cases e : ∃ i,v i = h
    · simp only [debit,dif_pos e,show duty P v h = P e.choose by funext x;exact dif_pos e]
      exact hd _ _
    simp [localCost,baseCost,duty,debit,e,Masks.ind]
  have H := dominated (duty P v) (tag k) (fun z => Masks.ind (serves k r z))
    (fun _ => ite_nonneg zero_le_one le_rfl) (debit v d) (by
      intro h z
      have t := loc h z
      unfold localCost baseCost at t
      convert t using 2 <;> congr! 3 <;> exact Subsingleton.elim _ _)
  simp_rw [debitProd,serves_iff] at H
  apply le_trans _ H
  apply avgMono
  intro a
  apply mul_le_mul_of_nonneg_right _ (ite_nonneg zero_le_one le_rfl)
  unfold Masks.ind
  split
  · rename_i u
    rw [if_pos]
    intro h
    unfold duty
    split
    · rename_i e
      simpa only [e.choose_spec] using u e.choose
    trivial
  split <;> norm_num

#print axioms assignmentBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
