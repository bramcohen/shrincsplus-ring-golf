import Uniform2754LateCensusDpStep
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! Splitting the list of masks is equivalent to choosing a subset of
the distinct lanes. The masks themselves may repeat. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I]

def partitionMasks (m : I → ℕ) (L : List I) (K : Finset I) :=
  ((L.filter (fun i => i ∈ K)).map m,(L.filter (fun i => i ∉ K)).map m)

theorem split_cons (u : ℕ) (L : List ℕ) (f : List ℕ × List ℕ → ℚ) :
    ((splits (u :: L)).map f).sum =
      ((splits L).map fun p => f (u :: p.1,p.2) + f (p.1,u :: p.2)).sum := by
  rw [splits]
  induction splits L with
  | nil => rfl
  | cons p l ih => simp [ih,add_assoc]

theorem split_sum (m : I → ℕ) (L : List I) (distinct : L.Nodup)
    (f : List ℕ × List ℕ → ℚ) :
    ((splits (L.map m)).map f).sum =
      ∑ K ∈ L.toFinset.powerset, f (partitionMasks m L K) := by
  induction L generalizing f with
  | nil => simp [splits,partitionMasks]
  | cons i L ih =>
    obtain ⟨out,nodup⟩ := List.nodup_cons.mp distinct
    have no : i ∉ L.toFinset := by simpa using out
    rw [List.map_cons,split_cons,ih nodup,List.toFinset_cons,sum_powerset_insert no,
      ←sum_add_distrib]
    apply sum_congr rfl
    intro K hK
    have off : i ∉ K := fun h => no (mem_powerset.mp hK h)
    have kept : L.filter (fun x => x ∈ insert i K) = L.filter (fun x => x ∈ K) := by
      apply List.filter_congr
      intro x hx
      have ne : x ≠ i := fun e => out (e ▸ hx)
      simp [ne]
    have dead : L.filter (fun x => x ∉ insert i K) = L.filter (fun x => x ∉ K) := by
      apply List.filter_congr
      intro x hx
      have ne : x ≠ i := fun e => out (e ▸ hx)
      simp [ne]
    unfold partitionMasks
    simp only [List.filter_cons,mem_insert_self,decide_true,if_true,not_true_eq_false,
      decide_false,Bool.false_eq_true,if_false,kept,dead,off,not_false_eq_true,List.map_cons]
    rw [add_comm]

theorem kept_length (m : I → ℕ) (L : List I) (distinct : L.Nodup) {K : Finset I}
    (sub : K ⊆ L.toFinset) : (partitionMasks m L K).1.length = K.card := by
  have eq : (L.filter (fun x => x ∈ K)).toFinset = K := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  simp only [partitionMasks,List.length_map]
  exact (List.toFinset_card_of_nodup (distinct.filter _)).symm.trans (congrArg card eq)

#print axioms split_sum
#print axioms kept_length
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
