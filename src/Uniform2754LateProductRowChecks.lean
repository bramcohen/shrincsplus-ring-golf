import Uniform2754LateProductFastRaw
import Uniform2754LateProductSetup

/-! Finite checks independent of the proof that the packed rates are adequate. -/
namespace Uniform2754.LateProduct.Fast

structure RowChecks (A : Bank) (C : Witness) (n u c : ℕ) : Prop where
  setup : setupOK C n u c = true
  rows : ∀ b, 1 ≤ b → b < 8 → ∀ i k, k ≤ n → fullOK C (run A) n u c b i k = true
  initial : ∀ k ≤ n, firstOK C (zero A) n u c k = true

def allK (n : ℕ) (f : ℕ → Bool) := (List.range (n+1)).all f

theorem atK {n : ℕ} {f : ℕ → Bool} (ok : allK n f = true) :
    ∀ k ≤ n, f k = true := by
  intro k hk
  exact List.all_eq_true.mp ok k (List.mem_range.mpr (Nat.lt_succ_of_le hk))

end Uniform2754.LateProduct.Fast
