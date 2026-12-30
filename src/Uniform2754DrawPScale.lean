import Uniform2754DrawPBatch
import Uniform2754DrawPCallsDraw
import Alias29ContactsGuardTail
import Alias29ContactsSource
import Alias29GridBill
import Alias29Host
import Alias29SafetyBundle
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows RateAudit Finset Census Batch Distinct
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
def ratio (P : Point) : ℚ := (P.K : ℚ) / 4002

theorem kmsg : (Alt131.K_MSG : ℚ) = 4002 := by norm_num [Alt131.K_MSG]

theorem ratio_pos (P : Point) : 0 < ratio P :=
  div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) P.hpos)) (by norm_num)

theorem full_mass (P : Point) :
    Uniform2754.Calls.DigestP.acceptance P = ratio P * Alt131.acc := by
  have key : ∀ x B : ℕ, ((x * (B * P.K) : ℕ) : ℚ) / 2^256 =
      ratio P * (((x * (B * Alt131.K_MSG) : ℕ) : ℚ) / 2^256) := by
    intro x B
    simp only [ratio, Nat.cast_mul, kmsg]
    field_simp
    <;> ring
  unfold Uniform2754.Calls.DigestP.acceptance Alt131.acc
  exact key _ _

theorem copies_scale (P : Point) :
    (_root_.Alias29.U2754.DigestP.copies P : ℚ) = ratio P * (_root_.Alias29.Digest.copies : ℚ) := by
  unfold _root_.Alias29.U2754.DigestP.copies _root_.Alias29.Digest.copies ratio
  push_cast
  field_simp
  <;> ring

theorem odds_scale (P : Point) (m : Mask (Fin 512)) :
    _root_.Alias29.U2754.DigestP.odds P m = ratio P * _root_.Alias29.Digest.odds m := by
  unfold _root_.Alias29.U2754.DigestP.odds _root_.Alias29.Digest.odds
  rw [copies_scale P]
  change (m.mass:ℚ) * (ratio P * _root_.Alias29.Digest.copies) *
      Fintype.card _root_.Alias29.U2754.DigestP.Ticket / 2^256 =
    ratio P * (m.mass * (_root_.Alias29.Digest.copies:ℚ) *
      Fintype.card _root_.Alias29.U2754.DigestP.Ticket / 2^256)
  ring

#print axioms odds_scale
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
