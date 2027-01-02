import Uniform2752LargeFirstBook36
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 36` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load36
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

def capsQ : List Nat := [386, 530, 818, 1394, 2546]
theorem caps_K : capsOf 36 Q36.K = capsQ := by decide +kernel
def thresholds : List ℕ := [190, 191, 192, 193, 194, 195, 197, 200, 203, 207, 211, 216, 218, 220]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 36 Wave.cap36 Q36.u Q36.d).getD s 0)) = true := by
  decide +kernel
private theorem words190 : Sieve.Later.Words.complete TK 36 190 = true := by decide +kernel
private theorem words191 : Sieve.Later.Words.complete TK 36 191 = true := by decide +kernel
private theorem words192 : Sieve.Later.Words.complete TK 36 192 = true := by decide +kernel
private theorem words193 : Sieve.Later.Words.complete TK 36 193 = true := by decide +kernel
private theorem words194 : Sieve.Later.Words.complete TK 36 194 = true := by decide +kernel
private theorem words195 : Sieve.Later.Words.complete TK 36 195 = true := by decide +kernel
private theorem words197 : Sieve.Later.Words.complete TK 36 197 = true := by decide +kernel
private theorem words200 : Sieve.Later.Words.complete TK 36 200 = true := by decide +kernel
private theorem words203 : Sieve.Later.Words.complete TK 36 203 = true := by decide +kernel
private theorem words207 : Sieve.Later.Words.complete TK 36 207 = true := by decide +kernel
private theorem words211 : Sieve.Later.Words.complete TK 36 211 = true := by decide +kernel
private theorem words216 : Sieve.Later.Words.complete TK 36 216 = true := by decide +kernel
private theorem words218 : Sieve.Later.Words.complete TK 36 218 = true := by decide +kernel
private theorem words220 : Sieve.Later.Words.complete TK 36 220 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 36) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words190, words191, words192, words193, words194, words195, words197, words200, words203, words207, words211, words216, words218, words220, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 36 ((Wave.coverage 36 Wave.cap36 Q36.u Q36.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 36 Wave.cap36 := Wave.valid36
theorem cyclic_book : Wave.Cyclic.Book 36 Wave.cap36 Q36.u Q36.d := Wave.Cyclic.witnessed Q36.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 36 capsQ (Wave.coverage 36 Wave.cap36 Q36.u Q36.d) thresholds [[5,50,698,59,707,635,6,78,7,70,79,8],[40,5,50,698,59,707,635,6,70],[6004,50,698,707,635],[6004,50,698,707,635,70],[6004,50,707,635,636,70,637],[6004,50,635,636,70,637],[50,635,70,637],[50,635,70,637],[364,50,635,70,637],[50,70,637],[50,7,70,637],[67,68,7,637],[67,68,7,637],[5734,67,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 36 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 36 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load36
