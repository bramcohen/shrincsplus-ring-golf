import Alias29Rescale
namespace Alias29.Radix
open Finset
set_option maxHeartbeats 2600000
theorem unpackLt (R x i : ℕ) (h : 0 < R) : unpack R x i < R := by
  rw [field]
  exact Nat.mod_lt _ h
theorem addAt (R x y i : ℕ) (h : ∀ j ≤ i, unpack R x j + unpack R y j < R) :
    unpack R (x+y) i = unpack R x i + unpack R y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [unpack] at h0 ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [unpack] at h0
    have he : (x+y)/R=x/R+y/R := by
      have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) h0
      rw [Nat.add_div hR]
      simp [not_le.mpr h0]
    rw [unpack,he,unpack,unpack]
    exact ih _ _ fun j hj => h (j+1) (Nat.succ_le_succ hj)
theorem scaleAt (R x y i : ℕ) (h : ∀ j ≤ i, x * unpack R y j < R) :
    unpack R (x*y) i = x * unpack R y i := by
  induction i generalizing y with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [unpack] at h0 ⊢
    rw [← Nat.mul_mod_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [unpack] at h0
    have he : x*y/R=x*(y/R) := by
      have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) h0
      conv => lhs; rw [← Nat.mod_add_div y R,mul_add,←mul_assoc,mul_comm x R,mul_assoc]
      rw [Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt h0,zero_add]
    rw [unpack,he,unpack]
    exact ih _ fun j hj => h (j+1) (Nat.succ_le_succ hj)
theorem sumAt {ι : Type} (R : ℕ) (s : Finset ι) (f : ι → ℕ) (i : ℕ)
    (h : ∀ j ≤ i, (∑ a ∈ s, unpack R (f a) j) < R) :
    unpack R (∑ a ∈ s, f a) i = ∑ a ∈ s, unpack R (f a) i := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp [field]
  | @insert a s ha ih =>
    simp only [sum_insert ha] at h ⊢
    have t (j : ℕ) (hj : j ≤ i) : unpack R (∑ a ∈ s, f a) j =
        ∑ a ∈ s, unpack R (f a) j :=
      ih j fun k hk => lt_of_le_of_lt (Nat.le_add_left _ _) (h k (hk.trans hj))
    rw [addAt,t i le_rfl]
    intro j hj
    rw [t j hj]
    exact h j hj
def ceilVector (bits n s x : ℕ) :=
  rescale bits n s (x + encode (2^bits) n (fun _ => 2^s-1))
theorem ceilAt (bits n s x i : ℕ) (hs : s < bits) (hi : i < n)
    (h : ∀ j ≤ i, unpack (2^bits) x j + (2^s-1) < 2^bits) :
    unpack (2^bits) (ceilVector bits n s x) i =
      (unpack (2^bits) x i + (2^s-1)) / 2^s := by
  have hc : 2^s-1 < 2^bits := lt_of_le_of_lt (Nat.le_add_left _ _) (h i le_rfl)
  have e (j : ℕ) (hj : j < n) :
      unpack (2^bits) (encode (2^bits) n (fun _ => 2^s-1)) j = 2^s-1 :=
    extract _ (by positivity) n _ (fun _ _ => hc) _ hj
  rw [ceilVector,rescaleEntry _ _ _ _ _ hs.le hi,addAt,e i hi]
  intro j hj
  rw [e j (hj.trans_lt hi)]
  exact h j hj
#print axioms ceilAt
#print axioms scaleAt
#print axioms sumAt
end Alias29.Radix
