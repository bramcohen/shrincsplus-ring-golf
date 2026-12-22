import Uniform2754IncompleteD1ScaleFields
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def bitFields (w n : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  vec w n fun i => if f i / 2^j % 2 = 1 then 2^w-1 else 0

theorem bitFieldsEq (w b n : ℕ) (f : ℕ → ℕ) (out : ∀ i ≥ n, f i = 0) :
    fieldMasks w b (bitFields w n f) f := by
  intro j _ i
  have room (k : ℕ) (_ : k < n) :
      (if f k / 2^j % 2 = 1 then 2^w-1 else 0) < 2^w := by
    split
    · exact Nat.sub_lt (by positivity) (by decide)
    positivity
  unfold bitFields
  by_cases h : i < n
  · rw [digitVec room h]
  rw [digitHigh (vecBound room) (by omega),out i (by omega)]
  simp

theorem fieldScaleVec {w b n : ℕ} (f m : ℕ → ℕ)
    (lim : ∀ i, f i < 2^b) (out : ∀ i ≥ n, f i = 0)
    (small : ∀ i < n, m i < 2^w) (room : ∀ i < n, f i * m i < 2^w)
    {i : ℕ} (hi : i < n) :
    digit w i (fieldScale b (bitFields w n f) (vec w n m)) = f i * m i := by
  rw [fieldScaleEq (bitFieldsEq w b n f out) lim _ _ i,digitVec small hi]
  intro k
  by_cases h : k < n
  · rw [digitVec small h]
    exact room k h
  rw [out k (by omega),zero_mul]
  positivity

#print axioms fieldScaleVec
end Uniform2754.SideEval.Wide.Thinning
