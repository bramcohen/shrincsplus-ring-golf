import Uniform2752InteriorBandStateValue
import Uniform2752InteriorBandEndCheck

/-! Read the terminal and initial conditions directly from
the assignment of flag, change and physical count at each date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Boundary Uniform2752InteriorBandTargets
set_option autoImplicit false
noncomputable section

structure Address where
  change : ℕ
  flag : ℕ
  count : ℕ

variable {X : Type} [Fintype X] {u q : ℕ} {p : Inputs} {guard : ℕ → ℕ → ℚ}

def continuation (p : Inputs) (a : ℕ → X → Address) (m : Bool) (b : ℕ) (x : X) :=
  p.responseAt b (a b x).change (a b x).flag (a b x).count m

theorem address_check (h : Ends u q p guard) (hq : q ≤ 28)
    (g : Program X) (a : ℕ → X → Address)
    (w0 : ∀ L s x, L < 11 → 0 ≤ g.w L s x) (init0 : ∀ s, 0 ≤ g.init s)
    (rows : ∀ L, L < 11 → ∀ s, ∃ r : Row X X,
      r.Check (g.w L s) (g.mark L s) (continuation p a false (L+1)) (continuation p a true (L+1))
        (continuation p a false L s) (continuation p a true L s))
    (terminal : ∀ s, (a 11 s).change = 0 ∧ ((a 11 s).flag = 0 ∨ (a 11 s).flag = 4) ∧
      (a 11 s).count ≤ 12 ∧ g.guard s ≤ guard (a 11 s).flag (a 11 s).count * 2^200)
    (legal : ∀ s, g.init s ≠ 0 → g.count s ≤ q)
    (mass : ∀ c ≤ 28, ∑ s with g.count s = c, g.init s = (binomial u q c : ℚ))
    (entry : ∀ s, g.init s ≠ 0 → a 0 s = ⟨0,0,g.count s⟩) :
    g.Checked p X (continuation p a false) (continuation p a true) := by
  refine h.checked hq g _ _ w0 init0 rows ?_ legal mass ?_
  · intro s
    obtain ⟨zero,f,c,t⟩ := terminal s
    refine ⟨_,_,f,c,t,?_⟩
    simp only [continuation,Inputs.responseAt,zero,Inputs.last_vector,component]
    exact ⟨le_rfl,le_rfl⟩
  intro s live
  simp only [continuation,Inputs.responseAt,entry s live,Inputs.first_vector p h.blocks,component]
  exact le_rfl

#print axioms address_check
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
