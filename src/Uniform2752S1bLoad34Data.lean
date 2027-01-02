import Uniform2752LargeFirstBook34
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 34` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load34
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

def capsQ : List Nat := [358, 494, 765, 1308, 2396]
theorem caps_K : capsOf 34 Q34.K = capsQ := by decide +kernel
def thresholds : List ℕ := [195, 196, 197, 198, 199, 200, 203, 206, 210, 214, 218, 220, 222]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 34 Wave.cap34 Q34.u Q34.d).getD s 0)) = true := by
  decide +kernel
private theorem words195 : Sieve.Later.Words.complete TK 34 195 = true := by decide +kernel
private theorem words196 : Sieve.Later.Words.complete TK 34 196 = true := by decide +kernel
private theorem words197 : Sieve.Later.Words.complete TK 34 197 = true := by decide +kernel
private theorem words198 : Sieve.Later.Words.complete TK 34 198 = true := by decide +kernel
private theorem words199 : Sieve.Later.Words.complete TK 34 199 = true := by decide +kernel
private theorem words200 : Sieve.Later.Words.complete TK 34 200 = true := by decide +kernel
private theorem words203 : Sieve.Later.Words.complete TK 34 203 = true := by decide +kernel
private theorem words206 : Sieve.Later.Words.complete TK 34 206 = true := by decide +kernel
private theorem words210 : Sieve.Later.Words.complete TK 34 210 = true := by decide +kernel
private theorem words214 : Sieve.Later.Words.complete TK 34 214 = true := by decide +kernel
private theorem words218 : Sieve.Later.Words.complete TK 34 218 = true := by decide +kernel
private theorem words220 : Sieve.Later.Words.complete TK 34 220 = true := by decide +kernel
private theorem words222 : Sieve.Later.Words.complete TK 34 222 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 34) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words195, words196, words197, words198, words199, words200, words203, words206, words210, words214, words218, words220, words222, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 34 ((Wave.coverage 34 Wave.cap34 Q34.u Q34.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 34 Wave.cap34 := Wave.valid34
theorem cyclic_book : Wave.Cyclic.Book 34 Wave.cap34 Q34.u Q34.d := Wave.Cyclic.witnessed Q34.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 34 capsQ (Wave.coverage 34 Wave.cap34 Q34.u Q34.d) thresholds [[6004,40,5,50,59,635,6,636,7,70,637,79],[50,635,70,637],[50,635,70,637],[50,635,70,637],[50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[364,50,70,637],[50,7,70,637],[712,67,68,7],[5734,67,7,637],[5734,67,7,637],[5734,67,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 34 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 34 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load34
