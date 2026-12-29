import Uniform2752InteriorBandProgram

/-! Group schedule witnesses by a state path. The price budget
is for the entire fiber, so distinct witnesses may induce the same
path without an implicit injectivity assumption. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Program
open InteriorFoldRecur

abbrev Trace (X : Type) (n : ℕ) := X × (Fin n → X)

variable {X J I : Type} [Fintype X] [Fintype J] {n : ℕ} (p : Program X)

def charge (u : Trace X n) :=
  p.init u.1 * (pathW p.w 0 u.1 u.2 * p.guard (vert u.1 u.2 (Fin.last n)) *
    (if marked p.mark 0 u.1 u.2 then 1 else 0))

theorem total_charge (n : ℕ) : ∑ u : Trace X n, p.charge u = p.amount n := by
  rw [Fintype.sum_prod_type]
  unfold amount markSum charge
  simp_rw [mul_sum]

theorem fiber_bound (S : Finset I) (trace : I → Trace X n) (price : I → ℚ)
    (pay : ∀ u, ∑ i ∈ S with trace i = u, price i ≤ p.charge u) :
    ∑ i ∈ S, price i ≤ p.amount n := by
  rw [← total_charge,← sum_fiberwise_of_maps_to (fun i _ => mem_univ (trace i))]
  exact sum_le_sum fun u _ => pay u

variable {p} {inputs : Inputs} {v e : ℕ → X → ℚ}

theorem Checked.price_bound (h : p.Checked inputs J v e) {x : ℕ}
    (recur : RecurTarget inputs.den inputs.front inputs.T0 inputs.T4 inputs.blocks inputs.initial)
    (eval : inputs.roundedValue = some x)
    (S : Finset I) (trace : I → Trace X inputs.blocks.length) (price : I → ℚ)
    (scale : ℚ) (pos : 0 < scale)
    (pay : ∀ u, ∑ i ∈ S with trace i = u, price i * scale ≤ p.charge u) :
    ∑ i ∈ S, price i ≤ x / scale := by
  rw [le_div_iff₀ pos,sum_mul]
  exact (p.fiber_bound S trace _ pay).trans (h.value_bound recur eval)

#print axioms Checked.price_bound
end Program
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
