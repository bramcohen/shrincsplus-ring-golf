import Uniform2754CarrierSlotPositive

/-! Group the terms of either menu by its three count changes before
multiplying by a continuation depending only on these changes. -/
namespace Uniform2754.CarrierSlot
open Finset
noncomputable section

variable {α β : Type*}

def amount (key : α → Index) (cost : α → ℚ) (xs : List α) (i : Index) :=
  (xs.map fun x => if key x = i then cost x else 0).sum

def collect (key : α → Index) (cost : α → ℚ) (xs : List α) (F : Index → ℚ) :=
  (xs.map fun x => cost x * F (key x)).sum

theorem group (key : α → Index) (cost : α → ℚ) (xs : List α) (F : Index → ℚ)
    (S : Finset Index) (mem : ∀ x ∈ xs, key x ∈ S) :
    collect key cost xs F = ∑ i ∈ S, amount key cost xs i * F i := by
  induction xs with
  | nil => simp [collect,amount]
  | cons x xs ih =>
    have eq := ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))
    change cost x * F (key x) + collect key cost xs F = _
    rw [eq]
    simp only [amount,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem (key x) (mem x List.mem_cons_self)]
    · simp
    intro i _ h
    simp [Ne.symm h]

theorem compare {key : α → Index} {cost : α → ℚ} {xs : List α} {F : Index → ℚ}
    {tag : β → Index} {rate : β → ℚ} {ys : List β} {G : Index → ℚ}
    (h : ∀ i, amount key cost xs i * F i ≤ amount tag rate ys i * G i) :
    collect key cost xs F ≤ collect tag rate ys G := by
  let S := (xs.map key).toFinset ∪ (ys.map tag).toFinset
  rw [group key cost xs F S (fun x hx => mem_union_left _ (List.mem_toFinset.mpr
      (List.mem_map_of_mem hx))),
    group tag rate ys G S (fun y hy => mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map_of_mem hy)))]
  exact sum_le_sum fun i _ => h i

theorem amount_nn {key : α → Index} {cost : α → ℚ} {xs : List α}
    (pos : ∀ x ∈ xs, 0 ≤ cost x) (i : Index) : 0 ≤ amount key cost xs i := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  split
  · exact pos x hx
  · exact le_rfl

theorem flat_sum {γ : Type*} [AddCommMonoid γ] (xs : List α) (ys : α → List β)
    (f : β → γ) (g : α → γ) (h : ∀ x, ((ys x).map f).sum = g x) :
    ((xs.flatMap ys).map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,h,ih,
      List.map_cons,List.sum_cons]

#print axioms compare
end
end Uniform2754.CarrierSlot
