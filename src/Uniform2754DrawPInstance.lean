import Uniform2754DrawDigest
import Uniform2754DrawMap
import Uniform2754DrawLayout
import Uniform2754DrawExactDraw
import Uniform2754CallsDraw
import Uniform2754DrawScale
import Uniform2754DrawPrice
import Uniform2754DrawLaw
import Uniform2754DrawPDigest
import Uniform2754DrawPMap
import Uniform2754DrawPLayout
import Uniform2754DrawPExactDraw
import Uniform2754DrawPCallsDraw
import Uniform2754DrawPScale
import Uniform2754DrawPPrice
import Uniform2754DrawPDraw
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.Instance
noncomputable section

/-- The reference point of the parametric family. -/
def P0 : _root_.Alias29.U2754.DigestP.Point := ⟨151, by norm_num, 98791, by norm_num⟩

theorem K_inst : P0.K = 4379 := rfl
theorem T_inst : P0.T = 98791 := rfl

theorem acceptance_inst :
    _root_.Uniform2754.Calls.DigestP.acceptance P0 = _root_.Uniform2754.Signing.acceptance := by
  have k : (29 * 151 : ℕ) = 4379 := rfl
  first
    | (unfold _root_.Uniform2754.Calls.DigestP.acceptance _root_.Uniform2754.Signing.acceptance; rfl)
    | simp only [_root_.Uniform2754.Calls.DigestP.acceptance, _root_.Uniform2754.Signing.acceptance,
        P0, _root_.Alias29.U2754.DigestP.Point.K, k]

theorem ratio_inst :
    Draw2754P.ratio P0 = Short2755.Primary.RootGame.Alias29.Draw2754.ratio := by
  unfold Draw2754P.ratio Short2755.Primary.RootGame.Alias29.Draw2754.ratio
    Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.scale
  norm_num [P0, _root_.Alias29.U2754.DigestP.Point.K]

theorem copies_inst :
    _root_.Alias29.U2754.DigestP.copies P0 = _root_.Alias29.U2754.Digest.copies := rfl

theorem calls_copies_inst :
    _root_.Uniform2754.Calls.DigestP.copies P0 = _root_.Uniform2754.Calls.Digest.copies := rfl

theorem cardinality_inst :
    Fintype.card (_root_.Alias29.U2754.DigestP.Accepted P0) =
      2^81 * 39 * 135 * 255^15 * 16773 * 4379 * 98791 := by
  rw [_root_.Alias29.U2754.DigestP.cardinality P0, K_inst, T_inst]

theorem localSize_inst (s : _root_.Alias29.U2754.DigestP.Place) :
    Fintype.card (_root_.Alias29.U2754.DigestP.Choice P0 s) =
      _root_.Alias29.rawMass s * (151 * 64 * 2^46 * 255^15 * 98791 * 16773) :=
  _root_.Alias29.U2754.DigestP.localSize P0 s

theorem unitCap_inst (k : Fin 3) :
    Draw2754P.unitCap P0 k = Short2755.Primary.RootGame.Alias29.Draw2754.unitCap k := by
  unfold Draw2754P.unitCap Short2755.Primary.RootGame.Alias29.Draw2754.unitCap
  rw [acceptance_inst]

example : _root_.Alias29.U2754.MapP.Input 151 = _root_.Alias29.U2754.Input := rfl
example : _root_.Alias29.U2754.MapP.Cells 151 = _root_.Alias29.U2754.Cells := rfl
theorem label_inst (p) :
    _root_.Alias29.U2754.MapP.Label 151 p = _root_.Alias29.U2754.Label p := rfl
example : _root_.Alias29.U2754.DigestP.Payload P0 = _root_.Alias29.U2754.Digest.Payload := rfl
example : _root_.Alias29.U2754.DigestP.Carry P0 = _root_.Alias29.U2754.Digest.Carry := rfl
theorem positionEquiv_inst :
    _root_.Alias29.U2754.MapP.positionEquiv 151 = _root_.Alias29.U2754.positionEquiv := rfl

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.Instance
