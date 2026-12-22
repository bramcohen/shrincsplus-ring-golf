import Uniform2754CompletePeakFiber
import Uniform2754CompleteTailMono
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Density
variable {s n : ℕ}
variable {d : ℕ} {S : Finset Seed}

/-- The first point after d can use up to eleven free directions.
Express the price in units of a common base with l bits. -/
theorem peakOfClosed (hd : d ≤ s) (hs : s ≤ 46)
    (closed : TailClosed (hd.trans hs) S) {l : ℕ} (hl : l ≤ 11) :
    bounded s S (((S.card : ℚ) / 2^46 / 2^l) * 2^(l-(s-d))) := by
  intro z
  have count : ((fiber S z).card : ℚ) * (2^(46-s) * 2^(min (s-d) 11)) ≤ S.card := by
    exact_mod_cast peakCopies hd hs closed z
  have power : (2 : ℚ)^l ≤ 2^(min (s-d) 11) * 2^(l-(s-d)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have prod := mul_le_mul_of_nonneg_left power
    (show 0 ≤ ((fiber S z).card : ℚ) * 2^(46-s) by positivity)
  rw [show (2 : ℚ)^46 = 2^(46-s) * 2^s by rw [← pow_add,Nat.sub_add_cancel hs]]
  calc
    _ ≤ ((S.card : ℚ) * 2^(l-(s-d))) / (2^(46-s) * 2^l) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← mul_assoc]
      refine prod.trans ?_
      rw [← mul_assoc,mul_assoc _ (2^(46-s) : ℚ)]
      exact mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by field_simp

theorem laneDensity (hd : d ≤ s) (hs : s ≤ 46)
    (closed : TailClosed (hd.trans hs) S) {l : ℕ} (hl : l ≤ 11) :
    meanBound s S ((S.card : ℚ) / 2^46 / 2^l) ∧
    bounded s S (((S.card : ℚ) / 2^46 / 2^l) * 2^(l-(s-d))) := by
  refine ⟨?_,peakOfClosed hd hs closed hl⟩
  have cap : (2 : ℕ)^l ≤ 2049 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans (by decide)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    meanOfClosed hs (closed.mono hs hd) (by positivity : 0 < (2 : ℕ)^l) cap

#print axioms laneDensity
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
