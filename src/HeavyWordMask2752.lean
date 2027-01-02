import HeavyReadCount2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

abbrev Mask := Finset (Fin 4)

def recover (g : Mask → ℕ) (M : Mask) : ℤ :=
  ∑ J ∈ Mᶜ.powerset, (-1:ℤ)^J.card * (g (M ∪ J) : ℤ)

theorem alternate (D : Mask) :
    ∑ J ∈ D.powerset, (-1:ℤ)^J.card = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi _ =>
    rw [sum_powerset_insert hi,if_neg (insert_ne_empty i D),← sum_add_distrib]
    apply sum_eq_zero
    intro J hJ
    rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hJ h)),pow_succ]
    ring

theorem indicator (A M : Mask) :
    (∑ J ∈ Mᶜ.powerset, if M ∪ J ⊆ A then (-1:ℤ)^J.card else 0) =
      if A = M then 1 else 0 := by
  by_cases h : M ⊆ A
  · have e : (Mᶜ.powerset.filter fun J => M ∪ J ⊆ A) = (A \ M).powerset := by
      ext J
      simp only [mem_filter,mem_powerset,union_subset_iff,Finset.subset_iff,
        mem_compl,mem_sdiff] at *
      grind
    rw [← sum_filter,e,alternate]
    have iff : A \ M = ∅ ↔ A = M := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun a => Subset.antisymm a h,fun a => a ▸ Subset.rfl⟩
    simp only [iff]
  · have ne : A ≠ M := fun e => h (e ▸ Subset.rfl)
    rw [if_neg ne]
    apply sum_eq_zero
    exact fun J _ => if_neg (fun u => h ((union_subset_iff.mp u).1))

theorem exact_count {T : Type} (s : Finset T) (m : T → Mask) (M : Mask) :
    recover (fun I => (s.filter fun x => I ⊆ m x).card) M =
      ((s.filter fun x => m x = M).card : ℤ) := by
  unfold recover
  have H (p : T → Prop) [DecidablePred p] :
      ((s.filter p).card : ℤ) = ∑ x ∈ s, if p x then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [H,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => indicator (m x) M

#print axioms alternate
#print axioms indicator
#print axioms exact_count
end Words
end
end Uniform2752.Heavy.Middle
