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

private theorem cast_atom {I : Type} [Fintype I] (law : Z → Law I) (z : Z) (i : I)
    (d : DecidablePred (fun b : (L.select eligible (S := fun _ => I) law).B =>
      (b.val.1,b.val.2) = (z,i))) :
    let T := L.select eligible (S := fun _ => I) law
    (∑ b ∈ @Finset.filter T.B (fun b => (b.val.1,b.val.2) = (z,i)) d univ,
      ENNReal.ofReal (T.w b : ℝ)) =
      ENNReal.ofReal ((if eligible (L.key z) then L.p z else 0 : ℚ) : ℝ) *
        ENNReal.ofReal ((law z).wt i : ℝ) := by
  let T := L.select eligible (S := fun _ => I) law
  have e := L.selector_atom eligible law z i
  have nn : 0 ≤ (if eligible (L.key z) then L.p z else 0 : ℚ) := by
    split
    · exact L.p_nn z
    · exact le_rfl
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => Rat.cast_nonneg.mpr (T.w_nn b)),
    ← Rat.cast_sum]
  rw [← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr nn), ← Rat.cast_mul]
  apply congrArg (fun t : ℚ => ENNReal.ofReal (t : ℝ))
  refine Eq.trans ?_ e
  apply Finset.sum_congr _ (fun _ _ => rfl)
  congr 1

theorem selector_mass :
    let T := L.drawn eligible dec
    SelectorMass (fun b : T.B => b.val.1) (fun b => b.val.2)
      (fun b => ENNReal.ofReal (T.w b : ℝ))
      (fun z => ENNReal.ofReal ((if eligible (L.key z) then L.p z else 0 : ℚ) : ℝ)) dec := by
  dsimp only [SelectorMass]
  intro z i
  rw [selector_prob]
  exact L.cast_atom eligible (fun y => selectorLaw (dec y)) z i _

end
end Uniform2752.Reader.Prep.Leaves
