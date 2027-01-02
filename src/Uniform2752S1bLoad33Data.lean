import Uniform2752LargeFirstBook33
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 33` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load33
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

def capsQ : List Nat := [343, 475, 739, 1267, 2323]
theorem caps_K : capsOf 33 Q33.K = capsQ := by decide +kernel
def thresholds : List ℕ := [197, 198, 199, 200, 201, 202, 205, 208, 211, 215, 219, 221, 223]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 33 Wave.cap33 Q33.u Q33.d).getD s 0)) = true := by
  decide +kernel
private theorem words197 : Sieve.Later.Words.complete TK 33 197 = true := by decide +kernel
private theorem words198 : Sieve.Later.Words.complete TK 33 198 = true := by decide +kernel
private theorem words199 : Sieve.Later.Words.complete TK 33 199 = true := by decide +kernel
private theorem words200 : Sieve.Later.Words.complete TK 33 200 = true := by decide +kernel
private theorem words201 : Sieve.Later.Words.complete TK 33 201 = true := by decide +kernel
private theorem words202 : Sieve.Later.Words.complete TK 33 202 = true := by decide +kernel
private theorem words205 : Sieve.Later.Words.complete TK 33 205 = true := by decide +kernel
private theorem words208 : Sieve.Later.Words.complete TK 33 208 = true := by decide +kernel
private theorem words211 : Sieve.Later.Words.complete TK 33 211 = true := by decide +kernel
private theorem words215 : Sieve.Later.Words.complete TK 33 215 = true := by decide +kernel
private theorem words219 : Sieve.Later.Words.complete TK 33 219 = true := by decide +kernel
private theorem words221 : Sieve.Later.Words.complete TK 33 221 = true := by decide +kernel
private theorem words223 : Sieve.Later.Words.complete TK 33 223 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 33) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words197, words198, words199, words200, words201, words202, words205, words208, words211, words215, words219, words221, words223, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 33 ((Wave.coverage 33 Wave.cap33 Q33.u Q33.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 33 Wave.cap33 := Wave.valid33
theorem cyclic_book : Wave.Cyclic.Book 33 Wave.cap33 Q33.u Q33.d := Wave.Cyclic.witnessed Q33.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 33 capsQ (Wave.coverage 33 Wave.cap33 Q33.u Q33.d) thresholds [[40,5,50,635,6,7,70,637,79],[50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[364,50,635,70,637],[50,70,637],[712,67,68,7],[67,68,7,637],[5734,67,7,637],[5734,67,7,637],[5734,67,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 33 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 33 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load33
