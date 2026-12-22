import Uniform2754LateProductPriceRaw

namespace Uniform2754.LateProduct
open Digits

def prior (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => get (2^96) x j

theorem prior_eq (x j : ℕ) : get (2^96) (2^96*x) j = prior x j := by
  cases j with
  | zero => simp [prior]
  | succ j => rw [Digits.succ,Nat.mul_div_cancel_left _ (by decide : 0 < 2^96)]; rfl

theorem encode_step (a : ℕ) (xs : List ℕ) (ha : a ≤ 8) (hn : xs.length < 28)
    (h : ∀ i, get (2^96) (encodeWeights xs) i ≤ 9^xs.length) (j : ℕ) :
    get (2^96) (encodeWeights (a::xs)) j =
      get (2^96) (encodeWeights xs) j + prior (encodeWeights xs) j * a := by
  have fit (i : ℕ) : get (2^96) (encodeWeights xs) i +
      get (2^96) (2^96*encodeWeights xs) i * a < 2^96 := by
    rw [prior_eq]
    have p : prior (encodeWeights xs) i ≤ 9^xs.length := by
      cases i with
      | zero => exact Nat.zero_le _
      | succ i => exact h i
    have q : 9^xs.length ≤ (9:ℕ)^27 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_trans (h i) q
    have := Nat.mul_le_mul (Nat.le_trans p q) ha
    omega
  have small (i : ℕ) (_ : i ≤ j) : get (2^96) (2^96*encodeWeights xs) i * a < 2^96 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (fit i)
  rw [encodeWeights,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm,
    Digits.add (by decide : 0 < 2^96), Digits.times (by decide) small,prior_eq]
  intro i hi
  rw [Digits.times (by decide) (fun t ht => small t (Nat.le_trans ht hi))]
  exact fit i

theorem encode_bound (xs : List ℕ) (hn : xs.length ≤ 28) (h : ∀ a ∈ xs, a ≤ 8) (j : ℕ) :
    get (2^96) (encodeWeights xs) j ≤ 9^xs.length := by
  induction xs generalizing j with
  | nil =>
    cases j with
    | zero => decide
    | succ j =>
      rw [encodeWeights,Digits.succ,show 1/2^96 = (0:ℕ) by decide]
      simp [Digits.get]
  | cons a xs ih =>
    rw [List.length_cons] at hn ⊢
    have ha := h a (by simp)
    have hh := ih (by omega) (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [encode_step a xs ha hn hh,Nat.pow_succ 9 xs.length]
    have hp : prior (encodeWeights xs) j ≤ 9^xs.length := by
      cases j with
      | zero => exact Nat.zero_le _
      | succ j => exact hh j
    have := Nat.mul_le_mul hp ha
    have := hh j
    omega

#print axioms encode_bound
end Uniform2754.LateProduct
