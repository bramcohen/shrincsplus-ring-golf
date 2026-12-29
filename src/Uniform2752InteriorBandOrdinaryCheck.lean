import Uniform2752InteriorBandRowScale
import Uniform2752InteriorBandPositiveResponse

/-! Apply a normalized advance certificate at an ordinary
date, restoring the incoming physical count scale. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} [Fintype X] {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

def Advances (p : Inputs) (a : ℕ → X → Address) (b c : ℕ) (w : X → ℚ)
    (mark : X → Prop) (u : QVec) :=
  ∃ r : Row X X, r.Check w mark (continuation p a false (b+1)) (continuation p a true (b+1))
    ((qat u (index b c)).1 / p.den) ((qat u (index b c)).2 / p.den)

theorem ordinary_check (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (ordinary : B.first = false)
    (unique : ((changes (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi).map Prod.fst).Nodup)
    {d : ℕ} {op : Op} {W : QFlags}
    (src : ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W)
    (plain : d = 0 → op = fi.plain ∧ W = (p.stateAt (b+1)).1) (c : ℕ)
    (a : ℕ → X → Address) (w f : X → ℚ) (mark : X → Prop)
    (nn : ∀ x, 0 ≤ w x) (up : ∀ x, f x ≤ scale b c * w x)
    (raw : Advances p a b c w mark (qadvance op W fi.f)) :
    ∃ r : Row X X, r.Check f mark (continuation p a false (b+1)) (continuation p a true (b+1))
      (p.responseAt b d fi.f c false) (p.responseAt b d fi.f c true) := by
  obtain ⟨r,h⟩ := raw
  have paid := uncompress h nn (continuation_nn _ _ _ _) (continuation_nn _ _ _ _)
    (show 0 ≤ scale b c by unfold scale; positivity) f up
  rw [advance_at] at paid
  rw [Inputs.ordinary_value hb atB nd hf ordinary unique src plain,
      Inputs.ordinary_value hb atB nd hf ordinary unique src plain]
  exact paid

#print axioms ordinary_check
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
