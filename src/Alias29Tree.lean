import Alias29Allocation
namespace Short2755.Primary.RootGame.Alias29
open Finset Moment
noncomputable section
set_option maxHeartbeats 5500000
variable {I : Type} (k : I → ℕ) (child : I → Bool → I)

def added (i : I) := k (child i false) + k (child i true) - k i

/-- Credit of a particular word. The state can include its history.
Distinct words remain distinct even if the transition merges states. -/
def credit : (n : ℕ) → I → (Fin n → Bool) → ℚ
  | 0, i, _ => k i
  | n+1, i, word =>
    if k i = 0 then 0 else
    credit n (child i (word 0)) (fun j => word j.succ) / 2^(added k child i)

theorem creditNN (n : ℕ) (i : I) (word : Fin n → Bool) : 0 ≤ credit k child n i word := by
  induction n generalizing i with
  | zero => simp [credit]
  | succ n ih =>
    rw [credit]
    split
    · exact le_rfl
    · exact div_nonneg (ih _ _) (by positivity)

theorem growth (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem splitCost {a b c : ℕ} (ha : 0 < a) :
    ((b:ℚ)+c)/2^(b+c-a) ≤ a := by
  rw [div_le_iff₀ (by positivity)]
  have h := Nat.mul_le_mul_right (b+c-a) (show 1 ≤ a from ha)
  have h' := Nat.mul_le_mul_left a (growth (b+c-a))
  have : b+c ≤ a*2^(b+c-a) := by
    rw [Nat.mul_add] at h'
    omega
  exact_mod_cast this

theorem creditSum (n : ℕ) (i : I) : ∑ w, credit k child n i w ≤ k i := by
  induction n generalizing i with
  | zero => simp [credit]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases h : k i = 0
    · simp [credit,h]
    simp only [credit, h, if_false, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← sum_div]
    rw [add_comm, ←add_div]
    exact (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by positivity)).trans
      (splitCost (Nat.pos_of_ne_zero h))

variable {O : Type} [Fintype O]
def share (root : O → I) (q n : ℕ) (p : O × (Fin n → Bool)) :=
  credit k child n (root p.1) p.2 / q

theorem totalShare (root : O → I) (q n : ℕ) (hq : ∑ j, k (root j) ≤ q) :
    ∑ p, share k child root q n p ≤ 1 := by
  by_cases h : q = 0
  · simp [share,h]
  unfold share
  rw [←sum_div, div_le_iff₀ (by positivity), one_mul, Fintype.sum_prod_type]
  apply (sum_le_sum (fun j _ => creditSum k child n (root j))).trans
  exact_mod_cast hq

theorem treeFee {b : ℚ} (hb : 0 < b) (root : O → I) (q n : ℕ) (hq : ∑ j, k (root j) ≤ q)
    (x y : O × (Fin n → Bool) → ℚ) (z : ℚ)
    (hz : ∀ j, share k child root q n j = 0 → y j = 0) (amount : ∑ j, y j ≤ z) :
    fee b z ≤ z - (∑ j, x j) +
      ∑ j, (x j - y j + (y j)^2 / share k child root q n j / (4*b)) :=
  paths hb x y _ z (fun _ => div_nonneg (creditNN _ _ _ _ _) (by positivity)) hz
    (totalShare k child root q n hq) amount
#print axioms treeFee
end
end Short2755.Primary.RootGame.Alias29
