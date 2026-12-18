import Uniform2754ImagesLists
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases)
variable (h : Draw)
theorem joined {s : Shp} (b n : ℕ) (l r : Indexed s) (f : Answers) :
    vls merkleNodeOf rsd (.join b n s s) ((l,r),f) =
      (combine b n (vls merkleNodeOf rsd s l) (vls merkleNodeOf rsd s r)).map
        (fun y => merkleNodeOf (f y)) := by rw [vls,lst];rfl

theorem listsEqual (e : ¬exception w p x h) (xs : RowsSpec) (j : ℕ)
    (ht : xs.length ≤ 5) (hj : (j+1)*2^xs.length ≤ 64)
    (bnd : (j+1)*2^xs.length ≤ w.owners) :
    vls merkleNodeOf rsd (tree w xs) ((climb w p x xs j ht hj).get h) =
    directList w p x (packets h) xs j := by
  induction xs generalizing j with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at hj bnd
    have eq : Fin.ofNat 64 j = ⟨j,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    rw [directList,eq,climb]
    exact privateList w p x h ⟨j,hj⟩ bnd e
  | cons bn xs ih =>
    obtain ⟨b,n⟩ := bn
    simp only [List.length_cons,Nat.pow_succ,←Nat.mul_assoc] at hj bnd
    have eq : (2*j+1+1)*2^xs.length = (j+1)*2^xs.length*2 := by ring
    have k : (2*j+1)*2^xs.length ≤ (2*j+1+1)*2^xs.length :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have jj : j < 32 := by have := Nat.le_mul_of_pos_right (j+1) (Nat.two_pow_pos xs.length);omega
    have hl : xs.length < 5 := by simp at ht;omega
    simp only [tree,climb,Reader.expand,branch_eq]
    erw [joined (s:=tree w xs) b n]
    rw [directList,mergeRead p h j xs.length jj hl,ih (2*j) _ _ (by omega),ih (2*j+1) _ _ (by omega)]
#print axioms listsEqual
end
end Uniform2754.Calls.Wire.Opening
