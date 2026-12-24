import Uniform2754DrawBatch
import Uniform2754Signing
import Uniform2754MarginDefs
import Alias29ExternalLocal
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows RateAudit Finset Census Batch Distinct
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
abbrev ratio := Reentry.Uniform2754.scale
abbrev acceptance := _root_.Uniform2754.Signing.acceptance
theorem ratio_pos : 0 < ratio := by decide +kernel
theorem full_mass : acceptance = ratio * Alt131.acc := by decide +kernel
theorem copies_scale : (copies : ℚ) = ratio * _root_.Alias29.Digest.copies := by decide +kernel
theorem odds_scale (m : Mask (Fin 512)) : odds m = ratio * _root_.Alias29.Digest.odds m := by
  unfold odds _root_.Alias29.Digest.odds
  rw [copies_scale]
  change (m.mass:ℚ) * (ratio * _root_.Alias29.Digest.copies) * Fintype.card Ticket / 2^256 =
    ratio * (m.mass * (_root_.Alias29.Digest.copies:ℚ) * Fintype.card Ticket / 2^256)
  ring

#print axioms odds_scale
end
end Short2755.Primary.RootGame.Alias29.Draw2754
