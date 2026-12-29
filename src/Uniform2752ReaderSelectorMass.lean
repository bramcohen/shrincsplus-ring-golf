import Uniform2752ReaderSelectorAtom
import Uniform2752ReaderSelectorLaw
import Uniform2752ReaderSelection

/-! Discharge the selector marginal used by the decoded rows comparison.
The exterior leaf weight is zero for an ineligible key. -/
namespace Uniform2752.Reader.Prep.Leaves
open Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755.Primary.RateAudit Finset
open _root_.Alias29.U2754.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000

variable {K Z : Type} [Fintype Z] [DecidableEq K]
    (L : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

def drawn : Tags K Z :=
  L.select eligible (S := fun _ => FibTab) (fun z => selectorLaw (dec z))

theorem selector_mass :
    let T := L.drawn eligible dec
    SelectorMass (fun b : T.B => b.val.1) (fun b => b.val.2)
      (fun b => ENNReal.ofReal (T.w b : ℝ))
      (fun z => ENNReal.ofReal ((if eligible (L.key z) then L.p z else 0 : ℚ) : ℝ)) dec := by
  let T := L.drawn eligible dec
  dsimp only [SelectorMass]
  intro z i
  have e := L.selector_atom eligible (fun y => selectorLaw (dec y)) z i
  have nn : 0 ≤ (if eligible (L.key z) then L.p z else 0 : ℚ) := by
    split
    · exact L.p_nn z
    · exact le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => Rat.cast_nonneg.mpr (T.w_nn b)),
    ← Rat.cast_sum, selector_prob]
  exact (congrArg (fun t : ℚ => ENNReal.ofReal (t : ℝ)) e).trans (by
    rw [Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr nn)])

end
end Uniform2752.Reader.Prep.Leaves
