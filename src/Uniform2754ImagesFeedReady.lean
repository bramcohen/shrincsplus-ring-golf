import Uniform2754ImagesMaximum
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Bases)
def feedReady (a : Table) : RowsSpec → ℕ → Prop
  | [],j => (directList w p x a [] j).length = capAt w []
  | z::xs,j => (directList w p x a (z::xs) j).length = capAt w (z::xs) ∧
      feedReady a xs (2*j) ∧ feedReady a xs (2*j+1)

theorem readyLength {a : Table} {xs : RowsSpec} {j : ℕ} (g : feedReady w p x a xs j) :
    (directList w p x a xs j).length = capAt w xs := by
  cases xs with
  | nil => exact g
  | cons => exact g.1

variable (h : Draw)
theorem readyTop (e : ¬exception w p x h) (xs : RowsSpec) (j : ℕ)
    (ht : xs.length ≤ 5) (hj : (j+1)*2^xs.length ≤ 64)
    (bnd : (j+1)*2^xs.length ≤ w.owners)
    (g : Goodn merkleNodeOf rsd (tree w xs) ((climb w p x xs j ht hj).get h).1) :
    (directList w p x (packets h) xs j).length = capAt w xs := by
    rw [←listsEqual w p x h e xs j ht hj bnd,vls,List.length_map,Goodn.len _ _ g]
    cases xs with
    | nil => rfl
    | cons z => cases z; rfl

theorem readyBranch (e : ¬exception w p x h) (xs : RowsSpec) (j : ℕ)
    (ht : xs.length ≤ 5) (hj : (j+1)*2^xs.length ≤ 64)
    (bnd : (j+1)*2^xs.length ≤ w.owners)
    (g : Goodn merkleNodeOf rsd (tree w xs) ((climb w p x xs j ht hj).get h).1) :
    feedReady w p x (packets h) xs j := by
  induction xs generalizing j with
  | nil => exact readyTop w p x h e _ _ ht hj bnd g
  | cons bn xs ih =>
    obtain ⟨b,n⟩ := bn
    refine ⟨readyTop w p x h e _ _ ht hj bnd g,?_⟩
    simp only [climb,Reader.expand,branch_eq,tree,Goodn] at g
    have bound := width_le w
    simp only [List.length_cons,Nat.pow_succ,←Nat.mul_assoc] at bnd
    have u : (2*j+1+1)*2^xs.length = (j+1)*2^xs.length*2 := by ring
    have z : (2*j+1+1)*2^xs.length ≤ w.owners := u.le.trans bnd
    have v : (2*j+1)*2^xs.length ≤ w.owners :=
      (Nat.mul_le_mul_right _ (Nat.le_succ (2*j+1))).trans z
    have a : xs.length ≤ 5 := by simp at ht;omega
    exact ⟨ih (2*j) a (v.trans bound) v g.1.1,ih (2*j+1) a (z.trans bound) z g.1.2⟩
#print axioms readyBranch
end
end Uniform2754.Calls.Wire.Opening
