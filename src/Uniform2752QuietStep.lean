import Uniform2752QuietHybrid

/-! Statement and proofs; built by the lead before landing.

Adapted from the step inside `Uniform2752QuietHybrid.hybrid_le` (same argument); changes: the step is stated on its own for a measure
`ν` that does not depend on the replaced slot (`quiet_slot_step`) or on the two slots of a coupled pair (`quiet_pair_step`), so that single helpers
and coupled pairs can be replaced one after the other.
Statement first. `sum_slot2`: a sum over site vectors is the sum over vectors with the slots `h1`, `h2` at `c0` and then over the sites
at `h1`, `h2`. `quiet_slot_step`: if `ν ≥ 0` does not depend on the site at `h` and for every `e0`
`∑ s, μ1 s * F (update e0 h s) ≤ ∑ s, μ2 s * F (update e0 h s)` then `∑ e, ν e * μ1 (e h) * F e ≤ ∑ e, ν e * μ2 (e h) * F e`.
`quiet_pair_step`: the same for two slots `h1 ≠ h2` and weights `N W : Site → Site → ℚ`, with the hypothesis summed over both sites.
The hypotheses are jointly satisfiable (for example `μ1 = μ2`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

theorem sum_slot2 (h1 h2 : H) (h12 : h1 ≠ h2) (c0 : Site) (Q : (H → Site) → ℚ) :
    ∑ e, Q e = ∑ e0 ∈ (univ : Finset (H → Site)).filter (fun e => e h1 = c0 ∧ e h2 = c0),
      ∑ s1 : Site, ∑ s2 : Site, Q (Function.update (Function.update e0 h1 s1) h2 s2) := by
  rw [sum_slot h2 c0 Q, sum_filter,
    sum_slot h1 c0 (fun e0 => if e0 h2 = c0 then ∑ s2 : Site, Q (Function.update e0 h2 s2) else 0),
    sum_filter, sum_filter]
  refine sum_congr rfl fun e1 _ => ?_
  by_cases ha : e1 h1 = c0
  · by_cases hb : e1 h2 = c0
    · simp [ha, hb, Function.update_of_ne h12.symm]
    · simp [ha, hb, Function.update_of_ne h12.symm]
  · simp [ha]

theorem quiet_slot_step (h : H) (ν : (H → Site) → ℚ) (hν0 : ∀ e, 0 ≤ ν e)
    (hνu : ∀ e s, ν (Function.update e h s) = ν e) (μ1 μ2 : Site → ℚ) (F : (H → Site) → ℚ)
    (hin : ∀ e0, ∑ s, μ1 s * F (Function.update e0 h s) ≤ ∑ s, μ2 s * F (Function.update e0 h s)) :
    ∑ e, ν e * μ1 (e h) * F e ≤ ∑ e, ν e * μ2 (e h) * F e := by
  rw [sum_slot h 0 (fun e => ν e * μ1 (e h) * F e), sum_slot h 0 (fun e => ν e * μ2 (e h) * F e)]
  refine sum_le_sum fun e0 _ => ?_
  have e1 : ∀ μ : Site → ℚ, ∑ s, ν (Function.update e0 h s) * μ ((Function.update e0 h s) h) *
      F (Function.update e0 h s) = ν e0 * ∑ s, μ s * F (Function.update e0 h s) := by
    intro μ
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [hνu, Function.update_self]
    ring
  show ∑ s, ν (Function.update e0 h s) * μ1 ((Function.update e0 h s) h) *
      F (Function.update e0 h s) ≤ ∑ s, ν (Function.update e0 h s) * μ2 ((Function.update e0 h s) h) *
      F (Function.update e0 h s)
  rw [e1 μ1, e1 μ2]
  exact mul_le_mul_of_nonneg_left (hin e0) (hν0 e0)

theorem quiet_pair_step (h1 h2 : H) (h12 : h1 ≠ h2) (ν : (H → Site) → ℚ) (hν0 : ∀ e, 0 ≤ ν e)
    (hνu : ∀ e s t, ν (Function.update (Function.update e h1 s) h2 t) = ν e)
    (N W : Site → Site → ℚ) (F : (H → Site) → ℚ)
    (hin : ∀ e0, ∑ s1, ∑ s2, N s1 s2 * F (Function.update (Function.update e0 h1 s1) h2 s2) ≤
      ∑ s1, ∑ s2, W s1 s2 * F (Function.update (Function.update e0 h1 s1) h2 s2)) :
    ∑ e, ν e * N (e h1) (e h2) * F e ≤ ∑ e, ν e * W (e h1) (e h2) * F e := by
  rw [sum_slot2 h1 h2 h12 0 (fun e => ν e * N (e h1) (e h2) * F e),
    sum_slot2 h1 h2 h12 0 (fun e => ν e * W (e h1) (e h2) * F e)]
  refine sum_le_sum fun e0 _ => ?_
  have e1 : ∀ V : Site → Site → ℚ, ∑ s1 : Site, ∑ s2 : Site,
      ν (Function.update (Function.update e0 h1 s1) h2 s2) *
        V ((Function.update (Function.update e0 h1 s1) h2 s2) h1)
          ((Function.update (Function.update e0 h1 s1) h2 s2) h2) *
        F (Function.update (Function.update e0 h1 s1) h2 s2) =
      ν e0 * ∑ s1, ∑ s2, V s1 s2 * F (Function.update (Function.update e0 h1 s1) h2 s2) := by
    intro V
    rw [mul_sum]
    refine sum_congr rfl fun s1 _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s2 _ => ?_
    rw [hνu, Function.update_self, Function.update_of_ne h12, Function.update_self]
    ring
  show ∑ s1 : Site, ∑ s2 : Site, ν (Function.update (Function.update e0 h1 s1) h2 s2) *
      N ((Function.update (Function.update e0 h1 s1) h2 s2) h1)
        ((Function.update (Function.update e0 h1 s1) h2 s2) h2) *
      F (Function.update (Function.update e0 h1 s1) h2 s2) ≤
    ∑ s1 : Site, ∑ s2 : Site, ν (Function.update (Function.update e0 h1 s1) h2 s2) *
      W ((Function.update (Function.update e0 h1 s1) h2 s2) h1)
        ((Function.update (Function.update e0 h1 s1) h2 s2) h2) *
      F (Function.update (Function.update e0 h1 s1) h2 s2)
  rw [e1 N, e1 W]
  exact mul_le_mul_of_nonneg_left (hin e0) (hν0 e0)

#print axioms sum_slot2
#print axioms quiet_slot_step
#print axioms quiet_pair_step
end
end Short2755.Primary.RootGame.Alias29.Reentry
