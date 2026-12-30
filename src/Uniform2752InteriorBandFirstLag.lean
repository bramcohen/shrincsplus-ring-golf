import Uniform2752InteriorBandRates

/-! Ordinary sites below the first donor lag. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport
set_option autoImplicit false

private theorem zeroDot (n : Nat) (r : List Nat) :
    dot (List.replicate n 0) r = 0 := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ i ih =>
    cases r with
    | nil => rfl
    | cons x xs => simp [List.replicate_succ,dot,ih]

private theorem zeroMax (n : Nat) (rs : List (List Nat)) :
    maxdot rs (List.replicate n 0) = 0 := by
  unfold maxdot
  induction rs with
  | nil => rfl
  | cons x xs ih => simpa only [List.foldl_cons,zeroDot,Nat.max_self] using ih

private def blanks := zero10 :: (List.range 10).map (fun _ => zero10)

theorem zeroFast (F : Fast) : fast F false blanks = 0 := by
  have a : early false blanks = 0 := rfl
  have b : jointPrices false blanks = List.replicate 32 0 := rfl
  have c (k : Nat) (hk : k < 6) :
      sel (blanks.getD (5+k) []) = List.replicate 8 0 := by
    have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases h with h|h|h|h|h|h <;> subst k <;> rfl
  unfold fast
  rw [a,b,zeroMax]
  have d (i : Nat) (hi : i ≤ 6) :
      (List.range i).foldl (fun s k => s + maxdot (F.lags.getD k [])
        (sel (blanks.getD (5+k) []))) 0 = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,ih (by omega),List.foldl_cons,c i hi,zeroMax]
      rfl
  rw [d 6 (by omega)]

theorem belowLag (F : Fast) (v : List (List Nat)) (s b f : Nat) (h : s < 10) :
    fast F false (zero10 :: (List.range 10).map fun i =>
      if s < 10+i then zero10 else take v b f (s-(10+i))) = 0 := by
  have lt (i : Nat) : s < 10+i := by omega
  simp only [lt,if_true]
  exact zeroFast F

#print axioms belowLag
end Uniform2752InteriorBandRates
