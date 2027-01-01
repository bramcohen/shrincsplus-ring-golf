import Uniform2752NonceGrid
import Uniform2752NonceCompare
import Uniform2752NonceClip

/-! Entry point for the projected issue count with comparison data exposed. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

structure Exceptions (Z J Y : Type) where
  test : J → Z → Prop
  pre : J → Bool × Y → Z → Prop
  over : J → Y → Z → Prop
  clip : J → Z → Prop

variable {Z J Y : Type} [Fintype Z] [Fintype J] [Fintype Y]

structure MapFacts (c : Exceptions Z J Y) (bad : Z → Prop) : Prop where
  num : Fintype.card J ≤ 2^320
  labels : Fintype.card Y = 131 * 2^121
  union : ∀ z, bad z → ∃ j, c.test j z
  split : ∀ j z, c.test j z → (∃ a, c.pre j a z) ∨ (∃ y, c.over j y z) ∨ c.clip j z
  preimage : ∀ j a, ((univ.filter (c.pre j a)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095
  bucket : ∀ j y, ((univ.filter (c.over j y)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^2042
  collision : ∀ j, ((univ.filter (c.clip j)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095

theorem rareMaps {c : Exceptions Z J Y} {bad : Z → Prop} (f : MapFacts c bad) :
    (∑ z, ind (bad z)) ≤ (Fintype.card Z : ℚ) / 2^1500 := by
  exact rare bad c.test f.num f.union fun j =>
    comparison (c.test j) (c.pre j) (c.over j) (c.clip j) f.labels (f.split j)
      (f.preimage j) (f.bucket j) (f.collision j)

structure RepeatFacts (V : Type) [Fintype V] (rep : V → Prop) where
  first : Fin 119808 → V → Prop
  cost : Fin 119808 → ℝ
  cover : ∀ v, rep v → ∃ i, first i v
  count : ∀ i, ((univ.filter (first i)).card : ℝ) ≤ Fintype.card V * cost i
  price : ∀ i, cost i ≤ fee

theorem repeats {V : Type} [Fintype V] {rep : V → Prop} (f : RepeatFacts V rep) :
    (∑ v, ind (rep v)) ≤ Fintype.card V * (119808 * Short2755.Windows.floorQ : ℚ) := by
  exact goodMap rep f.first (by simp) f.cover fun i =>
    firstComparison _ _ (f.count i) (f.price i)

variable {P Ω R S : Type} [Fintype P] [Fintype Ω] [Fintype R] [Fintype S]
    {T V : P → Type} [∀ p, Fintype (T p)] [∀ p, DecidableEq (T p)] [∀ p, Fintype (V p)]

theorem issueBound (π : ∀ p, Ω × R × S → T p) (issue : P → Ω × R × S → Prop)
    (bad : Ω × R × S → Prop) (I : Ω → R → S → Prop)
    (v : ∀ p, Ω × R × S → V p) (rep : ∀ p, T p → V p → Prop)
    (mult : ∀ p, T p → ℕ)
    -- Full destination balance (astra-w20).
    (PM : ∀ p t (g : V p → ℚ),
      (∑ z ∈ univ.filter (fun z => π p z = t), g (v p z)) =
        (mult p t : ℚ) * ∑ x, g x)
    (cover : ∀ z : Ω × R × S, I z.1 z.2.1 z.2.2 → ∃ p, issue p z)
    -- R3o (astra-w19), owner model (astra-w17).
    (activity : ∀ p z, issue p z → rep p (π p z) (v p z))
    (c : Exceptions (Ω × R × S) J Y) (maps : MapFacts c bad)
    (menu : ∀ p z, ¬ bad z → RepeatFacts (V p) (rep p (π p z))) :
    (∑ o, ∑ r, ∑ s, ind (I o r s)) ≤
      ((Fintype.card Ω : ℚ) * (Fintype.card R * Fintype.card S : ℚ)) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ o, ∑ r, ∑ s,
        places π (marked π issue) o r s :=
  hI π issue bad I v rep mult PM cover activity (rareMaps maps)
    (fun p z h => repeats (menu p z h))

#print axioms rareMaps
#print axioms repeats
#print axioms issueBound
#print axioms hK
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
