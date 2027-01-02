import Uniform2752LargeFirstBook29
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers

/-! For the width 32, load 29 book, all dates use one of eleven
coverage values. Check the actual polynomial resolution at each
distinct value before using it for the corresponding dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Finset Contacts Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

def thresholds : List ℕ := [206,207,208,209,211,214,217,220,224,225,227]

theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 29 Wave.cap29 Q29.u Q29.d).getD s 0)) = true := by
  decide +kernel

theorem words206 : Sieve.Later.Words.complete TK 29 206 = true := by decide +kernel
theorem words207 : Sieve.Later.Words.complete TK 29 207 = true := by decide +kernel
theorem words208 : Sieve.Later.Words.complete TK 29 208 = true := by decide +kernel
theorem words209 : Sieve.Later.Words.complete TK 29 209 = true := by decide +kernel
theorem words211 : Sieve.Later.Words.complete TK 29 211 = true := by decide +kernel
theorem words214 : Sieve.Later.Words.complete TK 29 214 = true := by decide +kernel
theorem words217 : Sieve.Later.Words.complete TK 29 217 = true := by decide +kernel
theorem words220 : Sieve.Later.Words.complete TK 29 220 = true := by decide +kernel
theorem words224 : Sieve.Later.Words.complete TK 29 224 = true := by decide +kernel
theorem words225 : Sieve.Later.Words.complete TK 29 225 = true := by decide +kernel
theorem words227 : Sieve.Later.Words.complete TK 29 227 = true := by decide +kernel

theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 29) = true := by
  simp only [thresholds,List.all_cons,List.all_nil,words206,words207,words208,words209,words211,
    words214,words217,words220,words224,words225,words227,Bool.and_self]

theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 29
      ((Wave.coverage 29 Wave.cap29 Q29.u Q29.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))

#print axioms threshold_dates
#print axioms threshold_words
#print axioms words_complete
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
