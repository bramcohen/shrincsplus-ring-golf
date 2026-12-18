import Uniform2754HighSourceOrderedEventKernel
import Uniform2754HighSourceFibre
/-!
Ratio lemmas for the b rows (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Generic probability, no Event content.

The b-row bound of a conditioned helper is a ratio `P(Base, E) / P(Base)` whose numerator is bounded by an UNCONDITIONED alias bound (`P(Hi, E) <= P(Hi) * rho`) and whose denominator is the mass of the all-false history,
`P(Base) >= P(Hi) * (1 - eps)` (ruling (C), 18 Dec).
* `prob_or_le` : `P(P) <= P(Q) + P(R)` when `P` implies `Q` or `R`.
* `base_mass` : the mass of `Base` is at least `P(Hi) - ∑_j P(Hi, bad j)` when `Hi` implies `Base` or some bad event.
* `ratio_le` : `P(Base, E) / P(Base) <= rho / (1 - eps)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section

theorem prob_or_le {A : Type} [Fintype A] (P Q R : A → Prop) (h : ∀ y, P y → Q y ∨ R y) :
    probability P ≤ probability Q + probability R := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hp : P y
  · rcases h y hp with hq | hr
    · by_cases hr : R y <;> simp [hp, hq, hr]
    · by_cases hq : Q y <;> simp [hp, hr, hq]
  · by_cases hq : Q y <;> by_cases hr : R y <;> simp [hp, hq, hr]

theorem base_mass {Hi Base : Ticket → Prop} {n : ℕ} (bad : Fin n → Ticket → Prop)
    (h : ∀ y, Hi y → Base y ∨ ∃ j, bad j y) :
    probability Hi ≤ probability Base + ∑ j, probability (fun y => Hi y ∧ bad j y) := by
  classical
  refine (prob_or_le Hi Base (fun y => Hi y ∧ ∃ j, bad j y) fun y hy => ?_).trans ?_
  · rcases h y hy with hb | hb
    · exact Or.inl hb
    · exact Or.inr ⟨hy, hb⟩
  · refine add_le_add (le_refl _) ?_
    refine (probMono (Q := fun y => ∃ j ∈ (Finset.univ : Finset (Fin n)), Hi y ∧ bad j y) ?_).trans ?_
    · intro y hy
      obtain ⟨j, hj⟩ := hy.2
      exact ⟨j, Finset.mem_univ _, hy.1, hj⟩
    · exact probUnion (Finset.univ : Finset (Fin n)) (fun j y => Hi y ∧ bad j y)

theorem ratio_le {Hi Base E : Ticket → Prop} {ρ ε : ℚ} (hε : ε < 1) (hρ : 0 ≤ ρ)
    (hmass : probability Hi * (1 - ε) ≤ probability Base)
    (hE : probability (fun y => Hi y ∧ E y) ≤ probability Hi * ρ)
    (hBH : ∀ y, Base y → Hi y) (hB0 : probability Base ≠ 0) :
    probability (fun y => Base y ∧ E y) / probability Base ≤ ρ / (1 - ε) := by
  have hpB : 0 < probability Base := lt_of_le_of_ne (probNN _) (Ne.symm hB0)
  have hpH : 0 < probability Hi := lt_of_lt_of_le hpB (probMono hBH)
  have hε' : 0 < 1 - ε := by linarith
  have hnum : probability (fun y => Base y ∧ E y) ≤ probability Hi * ρ :=
    (probMono fun y hy => ⟨hBH y hy.1, hy.2⟩).trans hE
  have hden : 0 < probability Hi * (1 - ε) := mul_pos hpH hε'
  rw [div_le_div_iff₀ hpB hε']
  calc probability (fun y => Base y ∧ E y) * (1 - ε)
      ≤ probability Hi * ρ * (1 - ε) := mul_le_mul_of_nonneg_right hnum hε'.le
    _ = ρ * (probability Hi * (1 - ε)) := by ring
    _ ≤ ρ * probability Base := mul_le_mul_of_nonneg_left hmass hρ

#print axioms base_mass
#print axioms ratio_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
