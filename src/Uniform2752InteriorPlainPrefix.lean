import Uniform2752InteriorShiftRows
import Uniform2752InteriorBandLinearRow
import Uniform2752InteriorBandStateAt

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem plain_prefix {n : ℕ} {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}
    (hd : 0 < p.den) (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (plain : B.first = false)
    (c : ℕ) (m : Bool) (l r : ℕ → Bool → Fin n)
    {P : Fin n → Fin n → Prop} {v : Fin n → ℚ} (ord : OrderedVec P v)
    (pair : ∀ e ∈ fi.plain.getD c [], ∀ a, P (l e.h a) (r e.h a))
    (left : ∀ e ∈ fi.plain.getD c [], ∀ a,
      component a (qat (p.vector (b+1) 0 (2*fi.f%8)) e.h) ≤ v (l e.h a))
    (right : ∀ e ∈ fi.plain.getD c [], ∀ a,
      component a (qat (p.vector (b+1) 0 ((2*fi.f+1)%8)) e.h) ≤ v (r e.h a)) :
    (p.den : ℚ) * component m (qat (p.vector b 0 fi.f) c) ≤
      ∑ j, (linearRow l r m (fi.plain.getD c []) j : ℚ) * v j := by
  have pos : (0 : ℚ) < p.den := by exact_mod_cast hd
  rw [Inputs.plain_vector hb atB nd hf, flagResult, plain, plain_at,
    mul_div_cancel₀ _ pos.ne']
  apply linear_upper
  intro e he a
  have hl := left e he a
  have hr := hl.trans (ord.2 _ _ (pair e he a))
  refine ⟨hl,max_le hr ?_⟩
  cases look : qlookup (p.stateAt (b+1)).1 ((2*fi.f+1)%8) with
  | none =>
    simpa only [children, Inputs.vector, if_true, look, Option.getD_none] using hr
  | some w =>
    simpa only [children, Inputs.vector, if_true, look, Option.getD_some] using right e he a

#print axioms plain_prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
