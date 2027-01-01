import Uniform2752ReaderGrid

/-!
# Entry 33 (`1.1.1.13.2.3`): `IdleGrid`

Transports `GridBounds` across changes to the idle slot `z none`
(`FactoryRows2752.md` §3).
-/

set_option autoImplicit false

open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open _root_.Uniform2752.Reader.Prep

theorem Ready2752.IdleGrid.checked
    {K Z Ω : Type} [Fintype Z] [DecidableEq K]
    [Fintype Ω] [Nonempty Ω] (F : K → Failures) (T : Tags K Z)
    (Q : ℕ) (z z' : Option T.B → Slot (Q-2))
    (hu : ∀ k, T.live k → usable (F k)) (Us : Ω → Prop)
    (X fee : PairValues Ω) (η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (same : ∀ b, z (some b) = z' (some b))
    (h : GridBounds F T Q z hu Us X fee η) :
    GridBounds F T Q z' hu Us X fee η := by
  refine ⟨h.count, ?_, h.path⟩
  have hsum : (∑ b, castQ (T.w b) * restAt F T Q z hu b) =
      ∑ b, castQ (T.w b) * restAt F T Q z' hu b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold restAt
    rw [same b]
  exact hsum ▸ h.source

#print axioms Ready2752.IdleGrid.checked
