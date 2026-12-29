import Uniform2752InteriorBandPhysicalDate

/-! Discharge the two-channel checks of a whole program from
its physical dates, initial distribution and terminal guard. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Boundary Uniform2752InteriorBandTargets
set_option autoImplicit false
noncomputable section

variable {X : Type} [Fintype X] {u q : ℕ} {p : Inputs} {guard : ℕ → ℕ → ℚ}

theorem physical_program {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ}
    (h : Ends u q p guard) (hq : q ≤ 28)
    (fit : EntryFit p.den p.blocks phys) (mix : MixFit p.front p.blocks H)
    (g : Program X) (a : ℕ → X → Address)
    (w0 : ∀ L s x, L < 11 → 0 ≤ g.w L s x) (init0 : ∀ s, 0 ≤ g.init s)
    (dates : ∀ L, L < 11 → ∀ s, PhysicalDate phys H p g a L s)
    (terminal : ∀ s, (a 11 s).change = 0 ∧ ((a 11 s).flag = 0 ∨ (a 11 s).flag = 4) ∧
      (a 11 s).count ≤ 12 ∧ g.guard s ≤ guard (a 11 s).flag (a 11 s).count * 2^200)
    (legal : ∀ s, g.init s ≠ 0 → g.count s ≤ q)
    (mass : ∀ c ≤ 28, ∑ s with g.count s = c, g.init s = (binomial u q c : ℚ))
    (entry : ∀ s, g.init s ≠ 0 → a 0 s = ⟨0,0,g.count s⟩) :
    g.Checked p X (continuation p a false) (continuation p a true) := by
  exact address_check h hq g a w0 init0
    (fun L lt s => (dates L lt s).check h fit mix lt) terminal legal mass entry

#print axioms physical_program
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
