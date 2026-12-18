import RootSize
namespace Short2755.Primary.RootSize
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit.Ledger
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {A J : Type} [Fintype A] [Fintype J]

def diagonal (f g : J → ℚ) := ∑ j, (f j - g j + (g j)^2/(4*d .equal))
def interaction (g : J → ℚ) := ((∑ j, g j)^2 - ∑ j, (g j)^2)/(4*d .equal)
theorem pathwise (x : ℚ) (f g : J → ℚ)
    (retained : ∑ j, f j ≤ x) (shrink : ∀ j, g j ≤ f j) :
    price x ≤ diagonal f g + interaction g + (x - ∑ j, f j) := by
  apply (optimal ((sum_le_sum (fun j _ => shrink j)).trans retained)).trans
  unfold diagonal interaction
  rw [sum_add_distrib,sum_sub_distrib,←sum_div]
  exact le_of_eq (by ring)

theorem residual (x : A → ℚ) (f g : A → J → ℚ) {p c r : ℚ}
    (retained : ∀ a, ∑ j, f a j ≤ x a) (shrink : ∀ a j, g a j ≤ f a j)
    (diag : umean A (fun a => diagonal (f a) (g a)) ≤ p)
    (cross : umean A (fun a => interaction (g a)) ≤ c)
    (missing : umean A (fun a => x a - ∑ j, f a j) ≤ r) :
    umean A (fun a => price (x a)) ≤ p + c + r := by
  have h := umean_mono (fun a => pathwise (x a) (f a) (g a) (retained a) (shrink a))
  rw [umean_add,umean_add] at h
  exact h.trans (add_le_add (add_le_add diag cross) missing)
theorem singlePath (f : A → ℚ) (m s : ℚ)
    (hm : umean A f = m) (hs : umean A (fun a => (f a)^2) ≤ s) :
    umean A (fun a => f a - tilt m s * f a + (tilt m s * f a)^2/(4*d .equal)) ≤ best m s := by
  have hd := (repricing .equal).1
  have e (a : A) : f a - tilt m s * f a + (tilt m s * f a)^2/(4*d .equal) =
      (1-tilt m s)*f a + ((tilt m s)^2/(4*d .equal))*(f a)^2 := by ring
  simp_rw [e,umean_add,umean_mul_left,hm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))
#print axioms residual
#print axioms singlePath
end
end Short2755.Primary.RootSize
