import Alias29Admitted
namespace Alias29.CDF
open Finset
set_option maxHeartbeats 3000000
def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc f n + f n
theorem acc_eq (f : ℕ → ℕ) (n : ℕ) : acc f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,sum_range_succ]
def axis (stride : ℕ) := acc (fun i => R^(stride*i)) 9
def shifts := axis 1 * (axis 17 * (axis 289 * (axis 4913 * 1)))
theorem shifts_eq : shifts = kernel := by
  let f (i : Fin 4) (j : Fin 9) := R^(17^i.val*j.val)
  have a (i : Fin 4) : axis (17^i.val) = ∑ j : Fin 9, f i j := by
    rw [axis,acc_eq,← Fin.sum_univ_eq_sum_range]
  have b : shifts = ∏ i : Fin 4, ∑ j : Fin 9, f i j := by
    simp only [← a,Fin.prod_univ_succ,Fin.prod_univ_zero]
    simp only [Fin.val_succ,Fin.val_zero,shifts,show (17:ℕ)^0 = 1 by decide,show (17:ℕ)^1 = 17 by decide,show (17:ℕ)^(1+1) = 289 by decide,show (17:ℕ)^(1+1+1) = 4913 by decide,Nat.zero_add]
  rw [b,Fintype.prod_sum (κ:=fun _ => Fin 9) f,kernel]
  apply sum_congr rfl
  intro s _
  unfold f
  rw [prod_pow_eq_pow_sum]
  apply congrArg (fun i : ℕ => R^i)
  simp [Fin.sum_univ_succ,idx,off]; ring
end Alias29.CDF
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29.CDF _root_.Alias29.Alphabet
set_option maxHeartbeats 2500000
def hist (w n : ℕ) := _root_.Alias29.CDF.acc (fun j =>
  let a := word w j
  R^(digit a 0 + 17*digit a 1 + 289*digit a 2 + 4913*digit a 3)) n
def packed (b : ℕ) := hist (lookup b) (radix b) * shifts
theorem exactHist (b : ℕ) : hist (lookup b) (radix b) = table (vec b) := by
  rw [hist,acc_eq,← Fin.sum_univ_eq_sum_range,table]
  apply sum_congr rfl
  intro z _
  simp only [vec,digitAt,idx, Nat.add_mod, Nat.mul_mod_right,zero_add,Nat.mod_mod]
  rfl
theorem exactCount (b : ℕ) (m : Quad) (hm : ∀ i, m i ≤ cap b + 1) :
    countAt (packed b) m = Contacts.admitted (4*b) (digitAt b) m := by
  rw [packed,exactHist,shifts_eq,counted b m hm]
#print axioms exactCount
end Short2755.Primary.RootGame.Alias29.Paths
