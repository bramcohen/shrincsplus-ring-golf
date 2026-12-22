import Uniform2754LightAutoTag
import Uniform2754LightJointStrip

/-! UNTESTED. Init-only. The `x` loop of `JointStrip.check` runs over `List.range (q+1-k)`, so every `x` in it has
`k + x <= q`. `all_range_of_fit` turns a per-`x` statement under `k + x <= q` into the whole loop, for any Boolean test.
Used with the head fact for the `x` loop of `JointStrip.check`. No `sorry`. -/
namespace Uniform2754.LightLiveFit

theorem all_range_of_fit (q k : Nat) (P : Nat → Bool) (h : ∀ x, k + x ≤ q → P x = true) :
    (List.range (q+1-k)).all P = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro x hx
  exact h x (by omega)

theorem fit_of_mem_range (q k x : Nat) (h : x ∈ List.range (q+1-k)) : k + x ≤ q := by
  simp only [List.mem_range] at h
  omega

#print axioms all_range_of_fit
#print axioms fit_of_mem_range
end Uniform2754.LightLiveFit
