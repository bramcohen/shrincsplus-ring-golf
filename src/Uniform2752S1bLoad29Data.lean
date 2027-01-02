import Uniform2752LargeFirstBook29
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 29` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load29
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

def capsQ : List Nat := [289, 405, 637, 1101, 2029]
theorem caps_K : capsOf 29 Q29.K = capsQ := by decide +kernel
def thresholds : List ℕ := [206, 207, 208, 209, 211, 214, 217, 220, 224, 225, 227]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 29 Wave.cap29 Q29.u Q29.d).getD s 0)) = true := by
  decide +kernel
private theorem words206 : Sieve.Later.Words.complete TK 29 206 = true := by decide +kernel
private theorem words207 : Sieve.Later.Words.complete TK 29 207 = true := by decide +kernel
private theorem words208 : Sieve.Later.Words.complete TK 29 208 = true := by decide +kernel
private theorem words209 : Sieve.Later.Words.complete TK 29 209 = true := by decide +kernel
private theorem words211 : Sieve.Later.Words.complete TK 29 211 = true := by decide +kernel
private theorem words214 : Sieve.Later.Words.complete TK 29 214 = true := by decide +kernel
private theorem words217 : Sieve.Later.Words.complete TK 29 217 = true := by decide +kernel
private theorem words220 : Sieve.Later.Words.complete TK 29 220 = true := by decide +kernel
private theorem words224 : Sieve.Later.Words.complete TK 29 224 = true := by decide +kernel
private theorem words225 : Sieve.Later.Words.complete TK 29 225 = true := by decide +kernel
private theorem words227 : Sieve.Later.Words.complete TK 29 227 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 29) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words206, words207, words208, words209, words211, words214, words217, words220, words224, words225, words227, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 29 ((Wave.coverage 29 Wave.cap29 Q29.u Q29.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 29 Wave.cap29 := Wave.valid29
theorem cyclic_book : Wave.Cyclic.Book 29 Wave.cap29 Q29.u Q29.d := Wave.Cyclic.witnessed Q29.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 29 capsQ (Wave.coverage 29 Wave.cap29 Q29.u Q29.d) thresholds [[40,364,50,7,70,637,79],[364,50,7,70,637],[50,7,70,637],[712,67,68,7],[712,67,68,7],[712,67,68,7,637],[5734,67,7,637],[5734,67,7,637],[6409,607,68,716,717],[6409,607,68,716],[6409,607,68,716,717]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 29 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 29 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load29
