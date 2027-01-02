import Uniform2752LargeFirstBook30
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 30` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load30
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

def capsQ : List Nat := [303, 423, 663, 1143, 2103]
theorem caps_K : capsOf 30 Q30.K = capsQ := by decide +kernel
def thresholds : List ℕ := [204, 205, 206, 207, 209, 212, 215, 219, 223, 224, 226]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 30 Wave.cap30 Q30.u Q30.d).getD s 0)) = true := by
  decide +kernel
private theorem words204 : Sieve.Later.Words.complete TK 30 204 = true := by decide +kernel
private theorem words205 : Sieve.Later.Words.complete TK 30 205 = true := by decide +kernel
private theorem words206 : Sieve.Later.Words.complete TK 30 206 = true := by decide +kernel
private theorem words207 : Sieve.Later.Words.complete TK 30 207 = true := by decide +kernel
private theorem words209 : Sieve.Later.Words.complete TK 30 209 = true := by decide +kernel
private theorem words212 : Sieve.Later.Words.complete TK 30 212 = true := by decide +kernel
private theorem words215 : Sieve.Later.Words.complete TK 30 215 = true := by decide +kernel
private theorem words219 : Sieve.Later.Words.complete TK 30 219 = true := by decide +kernel
private theorem words223 : Sieve.Later.Words.complete TK 30 223 = true := by decide +kernel
private theorem words224 : Sieve.Later.Words.complete TK 30 224 = true := by decide +kernel
private theorem words226 : Sieve.Later.Words.complete TK 30 226 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 30) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words204, words205, words206, words207, words209, words212, words215, words219, words223, words224, words226, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 30 ((Wave.coverage 30 Wave.cap30 Q30.u Q30.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 30 Wave.cap30 := Wave.valid30
theorem cyclic_book : Wave.Cyclic.Book 30 Wave.cap30 Q30.u Q30.d := Wave.Cyclic.witnessed Q30.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 30 capsQ (Wave.coverage 30 Wave.cap30 Q30.u Q30.d) thresholds [[40,364,5,50,635,7,70,637,79],[364,50,635,70,637],[50,635,70,637],[364,50,7,70,637],[712,67,68,7],[712,67,68,7],[67,68,7,637],[5734,67,7,637],[6409,607,68,716],[6409,607,68,716,717],[6409,607,68,716]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 30 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 30 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load30
