import Uniform2754OrderedGapPaidStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset
open _root_.Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 2600000

/-- Signed coefficients can be clipped individually once the mask sums
are complete. The denominator stays fixed along the binomial expansion. -/
def folded (A : ℕ → ℕ → ℤ) (p t : ℕ) :=
  ∑ j ∈ range (p+1), p.choose j * (A j (p-j+t)).toNat

theorem normalized {A : ℕ → ℕ → ℤ} {f : ℕ → ℕ → ℚ} {D p t r : ℕ}
    (pos : 0 < D)
    (coeff : ∀ j ≤ p, f j (p-j+t) ≤ ((A j (p-j+t)).toNat:ℚ) / D)
    (guard : folded A p t * 2^61 ≤ r * 32^p * 16^t * D) :
    Arrival.transformed f p t ≤ Directed.raw p t r := by
  refine le_trans ?_ (Directed.raw_bound pos guard)
  simp only [Arrival.transformed,folded,Nat.cast_sum,Nat.cast_mul,sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (coeff j (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)

theorem clipped {a : ℤ} {D : ℕ} {x : ℚ} (hx : x ≤ (a:ℚ) / D) :
    max 0 x ≤ (a.toNat:ℚ) / D := by
  refine max_le (by positivity) (hx.trans ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat a) (by positivity)

#print axioms normalized
#print axioms clipped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
