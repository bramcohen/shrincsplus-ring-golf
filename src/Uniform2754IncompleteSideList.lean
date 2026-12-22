import Uniform2754IncompleteSidePending
import Uniform2754IncompleteSideBound

namespace Uniform2754.SideEval
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem listDom {α : Type} [DecidableEq α] (f : α → Nat) (xs : List α) :
    ∑ x ∈ xs.toFinset, f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases e : x ∈ xs.toFinset
    · rw [insert_eq_of_mem e]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert e]
    exact Nat.add_le_add_left ih _

theorem tallyMap (a : Nat) (f : Nat × Row → Nat × Nat) (xs : List (Nat × Row)) :
    tally a (xs.map f) =
      (xs.map fun v => if a ≤ (f v).1 then (f v).2 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,←ih]
    cases f x
    rfl

variable (left : Nat → Nat) (fee : Nat → Nat → Nat) (gap stop scale : Nat)

def valueAt (b a : Nat) := (stateAt left fee gap stop scale b).row.read a

theorem incoming {α : Type} (S : Finset α) (b : α → Nat) (r a : Nat)
    (lo : r < stop) (inj : Set.InjOn b S)
    (active : ∀ z ∈ S, r < b z ∧ b z ≤ stop ∧ a ≤ left (b z) ∧ left (b z) ≤ r+gap) :
    ∑ z ∈ S, fee (b z) (valueAt left fee gap stop scale (b z) (r+gap+1)) ≤
      valueAt left fee gap stop scale r a := by
  let : DecidableEq Row := Classical.typeDecidableEq _
  let addr := fun z => (b z,(stateAt left fee gap stop scale (b z)).row)
  let f := fun u : Nat × Row =>
    if a ≤ left u.1 then fee u.1 (u.2.read (r+gap+1)) else 0
  have unique : Set.InjOn addr S :=
    fun _ hx _ hy e => inj hx hy (congrArg Prod.fst e)
  have sub : S.image addr ⊆ (stateAt left fee gap stop scale r).pending.toFinset := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨low,high,_,reach⟩ := active z hz
    exact List.mem_toFinset.mpr (listed _ _ _ _ _ _ _ low high reach)
  have cap := (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => Nat.zero_le (f u))).trans
    (listDom f _)
  rw [sum_image unique] at cap
  unfold valueAt
  rw [rowEq _ _ _ _ _ _ lo,Row.read,zero_add,tallyMap]
  refine le_trans (sum_le_sum fun z hz => ?_) cap
  dsimp only [f,addr]
  rw [if_pos (active z hz).2.2.1]

#print axioms incoming
end
end Uniform2754.SideEval
