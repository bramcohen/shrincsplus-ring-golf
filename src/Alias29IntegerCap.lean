import Alias29IntegerDigits
namespace Alias29.Integer
open Finset Radix
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 70000
def capFive (x : Five) (m : ℕ) :=
  x.a ≤ m ∧ x.b ≤ m ∧ x.c ≤ m ∧ x.d ≤ m ∧ x.e ≤ m
theorem bumpCap (p x y m : ℕ) (hp : p ≤ 2048) (hx : x ≤ m) (hy : y ≤ m) :
    bump p x y ≤ m*2048 := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left (2048-p) hx) (Nat.mul_le_mul_left p hy)) ?_
  rw [←add_mul,Nat.sub_add_cancel hp,mul_comm]
theorem initCap (k i : ℕ) (sq : Bool) (hi : i ≤ 4) : cellNum k i sq ≤ denom := by
  by_cases hk : k ≥ 4
  · simp [cellNum,hk]
  interval_cases k <;> interval_cases i <;> cases sq <;> decide +kernel
theorem batchCap (k : ℕ) (sq : Bool) (l : List ℕ) (h : ∀ j ∈ l, j ≤ 2048) :
    capFive (batch (fun i => cellNum k i sq) l) (denom*2048^l.length) := by
  induction l with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one,batch,List.foldr_nil,capFive]
    exact ⟨initCap k 0 sq (by decide),initCap k 1 sq (by decide),initCap k 2 sq (by decide),
      initCap k 3 sq (by decide),initCap k 4 sq (by decide)⟩
  | cons p l ih =>
    have hp := h p (by simp)
    obtain ⟨a,b,c,d,e⟩ := ih (fun j hj => h j (by simp [hj]))
    rw [List.length_cons,pow_succ,←mul_assoc]
    exact ⟨bumpCap _ _ _ _ hp a b,bumpCap _ _ _ _ hp b c,bumpCap _ _ _ _ hp c d,
      bumpCap _ _ _ _ hp d e,bumpCap _ _ _ _ hp e e⟩
theorem amountCap (k l z h : ℕ) (sq : Bool) (hh : h ≤ z) :
    amount k l z h sq ≤ denom*2048^(l+z) := by
  have len : (tickets l z h).length = l+z := by simp [tickets];omega
  have valid : ∀ j ∈ tickets l z h, j ≤ 2048 := by
    intro j hj; simp [tickets,List.mem_replicate] at hj; omega
  simpa only [len,amount] using (batchCap k sq _ valid).1
theorem ceilCap (x y m : ℕ) (hy : y > 0) (h : x ≤ y*m) : ceil x y ≤ m := by
  rw [ceil,Nat.div_le_iff_le_mul_add_pred hy]
  omega
theorem pointCap (k M D T N r : ℕ) (ht : T>0) (hn : N>0) (hm : M ≤ T) :
    point k M D T N r ≤ S := by
  unfold point
  dsimp only
  split
  · exact ceilCap _ _ _ ht (Nat.mul_le_mul_right _ hm)
  split
  · rename_i h
    apply ceilCap _ _ _ (by positivity)
    apply Nat.mul_le_mul_right
    rw [mul_comm _ T,←mul_assoc]
    exact le_trans (by omega : D ≤ M*N*2^r) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))
  · rename_i h
    have hd : 0 < D := by omega
    exact ceilCap _ _ _ (by positivity)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) hm))
#print axioms pointCap
end Alias29.Integer
namespace Alias29.Integer
open Radix
set_option exponentiation.threshold 65000
theorem readTerminal (u q k l z h i : ℕ) (hu : 0 < u) (hh : h ≤ z) (hi : i < 66) :
    unpack B (terminal u q k l z h) i =
    point k (amount k l z h false) (amount k l z h true * top u q * 2^16)
      (denom*2048^(l+z)) (bot u k) i := by
  rw [terminal,asDigits,extract _ (by decide) _ _ _ i hi]
  intro j _
  have hm := amountCap k l z h false hh
  have hp : 0 < zm := by decide +kernel
  have hd : 0 < denom := by decide +kernel
  exact lt_of_le_of_lt (pointCap _ _ _ _ _ _ (by positivity) (by unfold bot; positivity) hm)
    (show S < B by decide)
#print axioms readTerminal
end Alias29.Integer
