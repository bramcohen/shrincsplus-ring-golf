import Alias29Radix

/-! Read a packed sum without carries. Only lower digits and the
requested digit need bounds. -/
namespace Uniform2754.CarrierGrid
open Finset Alias29.Radix
set_option maxHeartbeats 1200000

variable {α : Type} {R : ℕ}

private theorem split_sum (s : Finset α) (v : α → ℕ) :
    ∑ a ∈ s, v a = (∑ a ∈ s, v a % R) + R * ∑ a ∈ s, v a / R := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => (Nat.mod_add_div _ _).symm

theorem unpack_sum (s : Finset α) (v : α → ℕ) (i : ℕ)
    (room : ∀ j ≤ i, (∑ a ∈ s, unpack R (v a) j) < R) :
    unpack R (∑ a ∈ s, v a) i = ∑ a ∈ s, unpack R (v a) i := by
  induction i generalizing v with
  | zero =>
    have h := room 0 le_rfl
    simp only [unpack] at h ⊢
    rw [split_sum (R:=R) s v, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have h := room 0 (Nat.zero_le _)
    simp only [unpack] at h ⊢
    rw [split_sum (R:=R) s v, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
    exact ih (fun a => v a / R) fun j hj => room (j+1) (by omega)

def mask (R m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => m + R * mask R m n

theorem unpack_mask {m : ℕ} (h : m < R) (n i : ℕ) (hi : i < n) :
    unpack R (mask R m n) i = m := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [mask,unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ i =>
      rw [mask,unpack,Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
      exact ih i (by omega)

theorem unpack_and (b x y i : ℕ) :
    unpack (2^b) (x &&& y) i = unpack (2^b) x i &&& unpack (2^b) y i := by
  induction i generalizing x y with
  | zero => simp only [unpack,Nat.and_mod_two_pow]
  | succ i ih => simp only [unpack,Nat.and_div_two_pow,ih]

theorem unpack_low {b m n x : ℕ} (h : m < 2^b)
    (ok : x &&& mask (2^b) m n = x) (i : ℕ) (hi : i < n) :
    unpack (2^b) x i ≤ m := by
  have e := congrArg (fun z => unpack (2^b) z i) ok
  rw [unpack_and, unpack_mask h n i hi] at e
  exact le_trans e.ge Nat.and_le_right

#print axioms unpack_sum
#print axioms unpack_low
end Uniform2754.CarrierGrid
