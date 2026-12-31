import Uniform2752QuietTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
def totalSeq (T0 : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => T0
 | n + 1 => 2 * totalSeq T0 f n + f n
theorem Dsol_total_ge (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (T0 : ℕ) (f : ℕ → ℕ)
  (hb : ∀ m, bits m ≤ 1) (h0 : T0 ≤ vtotal D0) (hf : ∀ m, f m ≤ vtotal (I m)) :
  ∀ n : ℕ, totalSeq T0 f n ≤ vtotal (Dsol bits I D0 n) := by
 intro n
 induction n with
 | zero => exact h0
 | succ n ih =>
   rw [vtotal_Dsol_succ bits I D0 n (hb n), totalSeq]
   exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (hf n)
#print axioms Dsol_total_ge
end Short2755.Primary.RootGame.Alias29.Reentry
