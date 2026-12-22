import Uniform2754LightWildPrefix
import Uniform2754LightSparseState

/-! UNTESTED. At stage one only the very first term can carry
ordinary mass. The other terms use a common wild multiplicity. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost Uniform2754.LightCountBill WarmCore.Intake.Light

private theorem firstScale (r v : Nat) (f g : Nat → Nat)
    (start : f 0 = v + r * g 0) (rest : ∀ z, f (z+1) = r * g (z+1)) (m : Nat) :
    sumTo f m = (if m = 0 then 0 else v) + r * sumTo g m := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    cases m with
    | zero => simp [sumTo, start]
    | succ j =>
      rw [sumTo, ih, rest j, show sumTo g (j+1+1) = sumTo g (j+1) + g (j+1) by rfl, Nat.mul_add]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_assoc]

def initialDigit (q k x : Nat) (root : Nat → Nat) (r : Nat) (T : Counts)
    (y a c n e : Nat) :=
  (if y = 0 ∧ c = 0 ∧ k+x ≤ q then root a * T 0 0 0 0 n e else 0) +
    (if r = 0 then 0 else r * bareDigit q k x T y c n e)

theorem pooled_initial (s : Setup) (q k x r : Nat) (T : Counts) (y a c n e : Nat) :
    pooledDigit q k x (s.state 0 k x) r T y a c n e =
      initialDigit q k x (fun j => s.state 0 k x 0 0 j 0 0) r T y a c n e := by
  have skip (v z : Nat) : (if v == 0 then 0 else v*z) = v*z := by
    by_cases h : v = 0 <;> simp [h]
  have guard (v : Nat) : (if r = 0 then 0 else r*v) = r*v := by
    by_cases h : r = 0 <;> simp [h]
  have first : (if y = 0 ∧ c = 0 ∧ k+x ≤ q then
      s.state 0 k x 0 0 a 0 0 * T 0 0 0 0 n e else 0) =
      (if q+1-k-x-y = 0 then 0 else s.state 0 k x y 0 a c 0 * T y 0 c 0 n e) := by
    by_cases h : y = 0 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := h
      by_cases lo : k+x ≤ q
      · simp [lo, show q+1-k-x ≠ 0 by omega]
      · simp [lo, show q+1-k-x = 0 by omega]
    · have z := s.state_zero_sparse k x y 0 a c 0 (by omega)
      rw [if_neg (by omega), z]
      simp
  simp only [pooledDigit, initialDigit, guard, first, bareDigit, skip]
  apply firstScale
  · simp [sumTo, Nat.add_mul]
  · intro z
    apply sumScale
    intro d
    rw [s.state_zero_sparse k x y (z+1) a c d (by omega), Nat.zero_add]

#print axioms pooled_initial
end Uniform2754.LightPriceDigits
