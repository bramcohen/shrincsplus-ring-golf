import Uniform2754IncompleteD1StripeShift

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

/-- Scale a mass by the factorial of the unused population. -/
def slotNorm (q c x : ℕ) := (q-c).factorial * x

theorem freshNorm {q c : ℕ} (hc : c ≤ q) (a x : ℕ) :
    slotNorm q (c+a) ((q-c).descFactorial a * x) =
      if c+a ≤ q then slotNorm q c x else 0 := by
  by_cases h : c+a ≤ q
  · rw [if_pos h,slotNorm,←Nat.sub_sub,←mul_assoc,
      Nat.factorial_mul_descFactorial (by omega : a ≤ q-c)]
    rfl
  rw [if_neg h,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q-c < a)]
  simp [slotNorm]

theorem resetNorm {q c h : ℕ} (hc : c ≤ q) (hh : h ≤ c) (x : ℕ) :
    slotNorm q h x = (q-h).descFactorial (c-h) * slotNorm q c x := by
  rw [slotNorm,slotNorm,←mul_assoc,Nat.mul_comm ((q-h).descFactorial _),
    show q-c = q-h-(c-h) by omega,
    Nat.factorial_mul_descFactorial (by omega : c-h ≤ q-h)]

theorem freshNormRead {w q n d c : ℕ} (hw : 0 < w) (hd : d < n) (hc : c ≤ q)
    (a x : ℕ) (v : ℕ → ℕ)
    (src : ∀ i ≤ q, digit w (d*(q+1)+i) x = slotNorm q i (v i)) :
    digit w (d*(q+1)+c) (freshShift w (q+1) n a x) =
      slotNorm q c (if a ≤ c then (q-(c-a)).descFactorial a * v (c-a) else 0) := by
  rw [freshRead hw hd (by omega : c < q+1)]
  split
  next h =>
    rw [src _ (by omega)]
    have eq := freshNorm (by omega : c-a ≤ q) a (v (c-a))
    rw [Nat.sub_add_cancel h,if_pos hc] at eq
    exact eq.symm
  simp [slotNorm]

#print axioms freshNormRead
#print axioms resetNorm
end Uniform2754.D1.Fresh
