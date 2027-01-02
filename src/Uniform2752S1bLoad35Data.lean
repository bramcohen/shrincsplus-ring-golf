import Uniform2752LargeFirstBook35
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 35` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load35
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

def capsQ : List Nat := [372, 512, 791, 1351, 2471]
theorem caps_K : capsOf 35 Q35.K = capsQ := by decide +kernel
def thresholds : List ℕ := [192, 193, 194, 195, 196, 197, 199, 201, 205, 209, 213, 217, 219, 221]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 35 Wave.cap35 Q35.u Q35.d).getD s 0)) = true := by
  decide +kernel
private theorem words192 : Sieve.Later.Words.complete TK 35 192 = true := by decide +kernel
private theorem words193 : Sieve.Later.Words.complete TK 35 193 = true := by decide +kernel
private theorem words194 : Sieve.Later.Words.complete TK 35 194 = true := by decide +kernel
private theorem words195 : Sieve.Later.Words.complete TK 35 195 = true := by decide +kernel
private theorem words196 : Sieve.Later.Words.complete TK 35 196 = true := by decide +kernel
private theorem words197 : Sieve.Later.Words.complete TK 35 197 = true := by decide +kernel
private theorem words199 : Sieve.Later.Words.complete TK 35 199 = true := by decide +kernel
private theorem words201 : Sieve.Later.Words.complete TK 35 201 = true := by decide +kernel
private theorem words205 : Sieve.Later.Words.complete TK 35 205 = true := by decide +kernel
private theorem words209 : Sieve.Later.Words.complete TK 35 209 = true := by decide +kernel
private theorem words213 : Sieve.Later.Words.complete TK 35 213 = true := by decide +kernel
private theorem words217 : Sieve.Later.Words.complete TK 35 217 = true := by decide +kernel
private theorem words219 : Sieve.Later.Words.complete TK 35 219 = true := by decide +kernel
private theorem words221 : Sieve.Later.Words.complete TK 35 221 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 35) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words192, words193, words194, words195, words196, words197, words199, words201, words205, words209, words213, words217, words219, words221, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 35 ((Wave.coverage 35 Wave.cap35 Q35.u Q35.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 35 Wave.cap35 := Wave.valid35
theorem cyclic_book : Wave.Cyclic.Book 35 Wave.cap35 Q35.u Q35.d := Wave.Cyclic.witnessed Q35.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 35 capsQ (Wave.coverage 35 Wave.cap35 Q35.u Q35.d) thresholds [[],[6004,40,5,50,698,59,707,635,6,78,7,70,637,79,8],[6004,50,707,635,636,70,637],[6004,50,635,636,70,637],[50,635,70,637],[50,635,70,637],[50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[50,70,637],[712,67,68,7],[67,68,7,637],[5734,67,7,637],[5734,67,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 35 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 35 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load35
