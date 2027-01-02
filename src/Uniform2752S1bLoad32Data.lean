import Uniform2752LargeFirstBook32
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 32` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load32
open Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks Retained.Compact
open Uniform2752InteriorBandTariffCheck (TK)
open Uniform2752InteriorBandSieveUpperRef
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 200000
set_option exponentiation.threshold 1400

def capsQ : List Nat := [330, 458, 714, 1226, 2250]
theorem caps_K : capsOf 32 Q32.K = capsQ := by decide +kernel
def thresholds : List ℕ := [199, 200, 201, 202, 204, 206, 209, 213, 216, 220, 222, 224]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 32 Wave.cap32 Q32.u Q32.d).getD s 0)) = true := by
  decide +kernel
private theorem words199 : Sieve.Later.Words.complete TK 32 199 = true := by decide +kernel
private theorem words200 : Sieve.Later.Words.complete TK 32 200 = true := by decide +kernel
private theorem words201 : Sieve.Later.Words.complete TK 32 201 = true := by decide +kernel
private theorem words202 : Sieve.Later.Words.complete TK 32 202 = true := by decide +kernel
private theorem words204 : Sieve.Later.Words.complete TK 32 204 = true := by decide +kernel
private theorem words206 : Sieve.Later.Words.complete TK 32 206 = true := by decide +kernel
private theorem words209 : Sieve.Later.Words.complete TK 32 209 = true := by decide +kernel
private theorem words213 : Sieve.Later.Words.complete TK 32 213 = true := by decide +kernel
private theorem words216 : Sieve.Later.Words.complete TK 32 216 = true := by decide +kernel
private theorem words220 : Sieve.Later.Words.complete TK 32 220 = true := by decide +kernel
private theorem words222 : Sieve.Later.Words.complete TK 32 222 = true := by decide +kernel
private theorem words224 : Sieve.Later.Words.complete TK 32 224 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 32) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words199, words200, words201, words202, words204, words206, words209, words213, words216, words220, words222, words224, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 32 ((Wave.coverage 32 Wave.cap32 Q32.u Q32.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 32 Wave.cap32 := Wave.valid32
theorem cyclic_book : Wave.Cyclic.Book 32 Wave.cap32 Q32.u Q32.d := Wave.Cyclic.witnessed Q32.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 32 capsQ (Wave.coverage 32 Wave.cap32 Q32.u Q32.d) thresholds [[40,5,50,635,6,7,70,637,79],[364,50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[364,50,70,637],[50,7,70,637],[712,67,68,7],[67,68,7,637],[5734,67,7,637],[5734,67,7,637],[6409,607,68,716]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 32 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 32 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load32
