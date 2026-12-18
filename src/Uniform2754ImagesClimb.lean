import Uniform2754ImagesSound
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable (w : Width) (p : Place) (x : Bases) (h : Draw)
def atLeaf (o : Fin 64) :=
  Goodn merkleNodeOf rsd (privateShape w) ((leaf p w o (x o).1 (x o).2).get h).1

theorem fromClimb (xs : RowsSpec) (j : ℕ) (ht : xs.length ≤ 5)
    (hj : (j+1)*2^xs.length ≤ 64) (o : Fin 64)
    (g : Goodn merkleNodeOf rsd (tree w xs) ((climb w p x xs j ht hj).get h).1)
    (lo : j * 2^xs.length ≤ o.val) (hi : o.val < (j+1)*2^xs.length) : atLeaf w p x h o := by
  induction xs generalizing j with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at lo hi
    have e : j = o.val := by omega
    subst j
    rw [climb] at g
    exact g
  | cons bn xs ih =>
    obtain ⟨b,n⟩ := bn
    simp only [climb,Reader.expand,branch_eq,tree,Goodn] at g
    simp only [List.length_cons,Nat.pow_succ,←Nat.mul_assoc] at hj lo hi
    have u : (2*j+1+1)*2^xs.length = (j+1)*2^xs.length*2 := by ring
    have v : (2*j)*2^xs.length = j*2^xs.length*2 := by ring
    by_cases e : o.val < (2*j+1)*2^xs.length
    · refine ih (2*j) (by simp at ht;omega) ?_ g.1.1 (by omega) e
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (by rw [show (2*j+1).succ = 2*j+1+1 by rfl,u];exact hj)
    · exact ih (2*j+1) (by simp at ht;omega) (by omega) g.1.2 (by omega) (by omega)
#print axioms fromClimb
end
end Uniform2754.Calls.Wire.Opening
