import Uniform2752ReaderPopulationGrid

/-! Project the first inactive issue before counting repeats. See NonceRisk2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {Z P : Type} {T : P → Type}

def marked (π : ∀ p, Z → T p) (issue : P → Z → Prop) (p : P) (t : T p) :=
  ∃ w, issue p w ∧ π p w = t

variable {Ω R S : Type} [Fintype Ω] [Fintype R] [Fintype S] [Fintype P]
    [∀ p, Fintype (T p)] [∀ p, DecidableEq (T p)]
    {V : P → Type} [∀ p, Fintype (V p)]

theorem hI (π : ∀ p, Ω × R × S → T p) (issue : P → Ω × R × S → Prop)
    (bad : Ω × R × S → Prop) (I : Ω → R → S → Prop)
    (v : ∀ p, Ω × R × S → V p) (rep : ∀ p, T p → V p → Prop)
    (mult : ∀ p, T p → ℕ)
    -- Destination marginal (astra-w20).
    (PM : ∀ p t (g : V p → ℚ),
      (∑ z ∈ univ.filter (fun z => π p z = t), g (v p z)) =
        (mult p t : ℚ) * ∑ x, g x)
    (cover : ∀ z : Ω × R × S, I z.1 z.2.1 z.2.2 → ∃ p, issue p z)
    -- R3o (astra-w19), owner model (astra-w17).
    (activity : ∀ p z, issue p z → rep p (π p z) (v p z))
    (rare : (∑ z, ind (bad z)) ≤ (Fintype.card (Ω × R × S) : ℚ) / 2^1500)
    (goodMap : ∀ p z, ¬ bad z →
      (∑ x, ind (rep p (π p z) x)) ≤
        Fintype.card (V p) * (119808 * Short2755.Windows.floorQ : ℚ)) :
    (∑ o, ∑ r, ∑ s, ind (I o r s)) ≤
      ((Fintype.card Ω : ℚ) * (Fintype.card R * Fintype.card S : ℚ)) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ o, ∑ r, ∑ s,
        places π (marked π issue) o r s := by
  refine grid_risk π (marked π issue) I bad (fun p z => ¬ bad z ∧ issue p z) ?_ rare ?_
  swap
  · intro p t
    dsimp only
    let A := univ.filter (fun z => π p z = t)
    by_cases ex : ∃ w, (¬ bad w ∧ issue p w) ∧ π p w = t
    · obtain ⟨w, ⟨hw, hi⟩, rfl⟩ := ex
      have mark : marked π issue p (π p w) := ⟨w, hi, rfl⟩
      have sz := PM p (π p w) (fun _ => 1)
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at sz
      rw [ind_one mark, mul_one, sz, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (goodMap p w hw)
        (Nat.cast_nonneg (α := ℚ) (mult p (π p w))))
      rw [← PM p (π p w) (fun x => ind (rep p (π p w) x))]
      refine sum_le_sum fun z hz => ?_
      have he := (mem_filter.mp hz).2
      by_cases h : ¬ bad z ∧ issue p z
      · rw [ind_one h, ← he, ind_one (activity p z h.2)]
      · rw [show ind (¬ bad z ∧ issue p z) = 0 by simp [ind,h]]
        exact ind_nn _
    · have zero : ∀ z ∈ A, ind (¬ bad z ∧ issue p z) = 0 := by
        intro z hz
        have hn : ¬ (¬ bad z ∧ issue p z) := fun h => ex ⟨z,h,(mem_filter.mp hz).2⟩
        simp [ind,hn]
      rw [sum_eq_zero zero]
      have hn := ind_nn (marked π issue p t)
      unfold Short2755.Windows.floorQ
      positivity
  · intro z hz
    by_cases h : bad z
    · exact Or.inl h
    obtain ⟨p,hp⟩ := cover z hz
    exact Or.inr ⟨p,h,hp⟩

#print axioms hI
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
