import Uniform2752NonceTransfer

/-! hK for the two population wrappers of 297b9de89. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {P Ω R S A : Type} [Fintype P] [Fintype Ω] [Fintype R] [Fintype S]
    {T : P → Type} {N : ℕ}

abbrev Marks (π : ∀ p, Ω × R × S → T p) (issue : P → Ω × R × S → Prop)
    (z : Ω × R × S) := {p // marked π issue p (π p z)}

theorem hK (π : ∀ p, Ω × R × S → T p) (issue : P → Ω × R × S → Prop)
    (live : Ω → Prop) (ε : ℚ) (star mid : Ω → R → S → ℚ)
    (size : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω)
    (d : ∀ z, RealData (Marks π issue z) A)
    (s : ∀ z : Ω × R × S, live z.1 → ServiceData (Marks π issue z) N)
    (realFacts : ∀ z, RealFacts (d z))
    (serviceFacts : ∀ z h, ServiceFacts (d z) (s z h))
    (stars : ∀ z h, (Fintype.card {i // (s z h).star i} : ℚ) ≤ star z.1 z.2.1 z.2.2)
    (middles : ∀ z h, (Fintype.card {i // (s z h).mid i} : ℚ) ≤ mid z.1 z.2.1 z.2.2)
    (s0 : ∀ o r a, 0 ≤ star o r a) (m0 : ∀ o r a, 0 ≤ mid o r a) :
    119808 * (∑ o, ∑ r, ∑ a, places π (marked π issue) o r a) ≤
      (∑ o, ∑ r, ∑ a, star o r a) + 119808 * (∑ o, ∑ r, ∑ a, mid o r a) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (Fintype.card R * Fintype.card S : ℚ)) := by
  apply grid_slots π (marked π issue) live ε star mid size
  · intro o r a h
    rw [places_card]
    let z : Ω × R × S := (o,r,a)
    exact (onBound (realFacts z) (serviceFacts z h)).trans
      (add_le_add (stars z h) (mul_le_mul_of_nonneg_left (middles z h) (by norm_num)))
  · intro o r a _
    rw [places_card]
    exact ⟨offBound (realFacts (o,r,a)), s0 o r a, m0 o r a⟩

#print axioms hK
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
