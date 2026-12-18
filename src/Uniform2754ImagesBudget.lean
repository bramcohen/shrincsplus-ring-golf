import Uniform2754ImagesCharges
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases)
variable (h : Draw)
theorem listCost (e : ¬exception w p x h) (xs : RowsSpec) (j : ℕ)
    (ht : xs.length ≤ 5) (hj : (j+1)*2^xs.length ≤ 64)
    (bnd : (j+1)*2^xs.length ≤ w.owners) (t : ℕ) :
    Weighted.work merkleNodeOf rsd Owner.ftsWeight (tree w xs) (xs.length+2) t
      ((climb w p x xs j ht hj).get h).1 = demands w p x (packets h) xs j t := by
  induction xs generalizing j t with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at hj bnd
    rw [demands,climb]
    exact underCharge w p x h ⟨j,hj⟩ bnd e t
  | cons bn xs ih =>
    obtain ⟨b,n⟩ := bn
    simp only [List.length_cons,Nat.pow_succ,←Nat.mul_assoc] at hj bnd
    have eq : (2*j+1+1)*2^xs.length = (j+1)*2^xs.length*2 := by ring
    have k : (2*j+1)*2^xs.length ≤ (2*j+1+1)*2^xs.length :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have a : (2*j+1)*2^xs.length ≤ w.owners := by omega
    have z : (2*j+1+1)*2^xs.length ≤ w.owners := by omega
    simp only [tree,climb,Reader.expand,branch_eq,List.length_cons]
    erw [nodeCharge (s:=tree w xs) b n _ _ (xs.length+2) t (by omega)]
    rw [listsEqual w p x h e xs (2*j) _ _ a,listsEqual w p x h e xs (2*j+1) _ _ z]
    dsimp only
    rw [ih (2*j) _ _ a,ih (2*j+1) _ _ z,demands]
#print axioms listCost
end
end Uniform2754.Calls.Wire.Opening
