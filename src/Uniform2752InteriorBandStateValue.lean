import Uniform2752InteriorBandStateAt

/-! Read both continuation components at an ordinary block,
with the physical count scale outside the table division. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Inputs
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Boundary
set_option autoImplicit false
noncomputable section

variable {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

theorem ordinary_value (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (ordinary : B.first = false)
    (unique : ((changes (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi).map Prod.fst).Nodup)
    {d : ℕ} {op : Op} {W : QFlags}
    (src : ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W)
    (plain : d = 0 → op = fi.plain ∧ W = (p.stateAt (b+1)).1) (c : ℕ) (mark : Bool) :
    p.responseAt b d fi.f c mark = scale b c *
      (component mark (qadvRow (children W fi.f).1 (children W fi.f).2
        (op.getD (index b c) [])) / p.den) := by
  unfold responseAt
  by_cases zero : d = 0
  · obtain ⟨rfl,rfl⟩ := plain zero
    rw [zero,plain_vector hb atB nd hf,flagResult,ordinary,plain_at]
  rw [changed_vector hb atB nd hf ordinary unique zero src,scale_at,advance_at]
  rfl

theorem first_value (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (first : B.first = true)
    (c : ℕ) (mark : Bool) :
    p.responseAt b 0 fi.f c mark = scale b c * component mark
      (qat (qflagStep p.den p.front (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 true fi).1
        (index b c)) := by
  rw [responseAt,plain_vector hb atB nd hf,flagResult,first]

#print axioms ordinary_value
#print axioms first_value
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Inputs
