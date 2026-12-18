import Alias29RowAtom
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
def aligned (i : ℕ) : List Atom :=
  ((List.range 4).filter (fun j => decide (i ≤ j))).map
    (fun j => ⟨i,j,j,2^(3-j+i),0⟩) ++ [⟨i,4,4,2^i,1⟩]
def incoming (boost j : ℕ) : List Atom :=
  ⟨0,0,j,16,0⟩ :: ⟨j,j+1,4,16*boost,0⟩ :: aligned (j+1)
def cohort (start boost : ℕ) (late : Bool) : List Atom :=
  ((List.range 4).filter (fun j => decide (start ≤ j) && (decide (2 ≤ j) == late))).flatMap (incoming boost)
def evalList (b base : ℕ) (t : Quad) (l : List Atom) := (l.map (rowAtom b base t)).sum
def productAt (b base start boost k a d : ℕ) (t : Quad) :=
  (evalList b base t (aligned 0))^k *
  (evalList b base t (cohort start boost false))^a *
  (evalList b base t (cohort start boost true))^d
def sumCopies (l : List Atom) := (l.map Atom.copies).sum
theorem profileLimits : (∀ i < 5, sumCopies (aligned i) = 16) ∧
    (∀ j < 4, sumCopies (incoming 2 j) = 64 ∧ sumCopies (incoming 0 j) = 32) ∧
    (∀ start < 5, ∀ late : Bool, sumCopies (cohort start 2 late) ≤ 128 ∧
      sumCopies (cohort start 0 late) ≤ 64) := by decide +kernel

theorem eval_as_sum (b base : ℕ) (t : Quad) (ht : ∀ i, t i ≤ cap b+1) (l : List Atom) :
    evalList b base t l = ∑ j : Fin l.length, ∑ z : Fin (radix b),
      if visits b (l.get j) t ∧ sends b (l.get j) z t
      then (l.get j).copies * base^(l.get j).stay else 0 := by
  simp_rw [← expand b base _ t ht]
  rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  change _ = ((List.finRange l.length).map ((rowAtom b base t) ∘ l.get)).sum
  rw [← List.map_map,List.map_get_finRange]
  rfl
#print axioms eval_as_sum
end Short2755.Primary.RootGame.Alias29.Paths
