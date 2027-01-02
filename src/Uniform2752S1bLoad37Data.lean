import Uniform2752LargeFirstBook37
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 37` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load37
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

def capsQ : List Nat := [401, 549, 845, 1437, 2621]
theorem caps_K : capsOf 37 Q37.K = capsQ := by decide +kernel
def thresholds : List ℕ := [188, 189, 190, 191, 192, 193, 195, 198, 202, 206, 210, 215, 217, 219]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 37 Wave.cap37 Q37.u Q37.d).getD s 0)) = true := by
  decide +kernel
private theorem words188 : Sieve.Later.Words.complete TK 37 188 = true := by decide +kernel
private theorem words189 : Sieve.Later.Words.complete TK 37 189 = true := by decide +kernel
private theorem words190 : Sieve.Later.Words.complete TK 37 190 = true := by decide +kernel
private theorem words191 : Sieve.Later.Words.complete TK 37 191 = true := by decide +kernel
private theorem words192 : Sieve.Later.Words.complete TK 37 192 = true := by decide +kernel
private theorem words193 : Sieve.Later.Words.complete TK 37 193 = true := by decide +kernel
private theorem words195 : Sieve.Later.Words.complete TK 37 195 = true := by decide +kernel
private theorem words198 : Sieve.Later.Words.complete TK 37 198 = true := by decide +kernel
private theorem words202 : Sieve.Later.Words.complete TK 37 202 = true := by decide +kernel
private theorem words206 : Sieve.Later.Words.complete TK 37 206 = true := by decide +kernel
private theorem words210 : Sieve.Later.Words.complete TK 37 210 = true := by decide +kernel
private theorem words215 : Sieve.Later.Words.complete TK 37 215 = true := by decide +kernel
private theorem words217 : Sieve.Later.Words.complete TK 37 217 = true := by decide +kernel
private theorem words219 : Sieve.Later.Words.complete TK 37 219 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 37) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words188, words189, words190, words191, words192, words193, words195, words198, words202, words206, words210, words215, words217, words219, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 37 ((Wave.coverage 37 Wave.cap37 Q37.u Q37.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 37 Wave.cap37 := Wave.valid37
theorem cyclic_book : Wave.Cyclic.Book 37 Wave.cap37 Q37.u Q37.d := Wave.Cyclic.witnessed Q37.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 37 capsQ (Wave.coverage 37 Wave.cap37 Q37.u Q37.d) thresholds [[40,5,50,698,59,707,635,6,78,70,79,8],[40,5,50,698,707],[40,49,50,698,707],[40,50,698,707,635],[6004,40,50,698,707,635],[6004,40,50,698,707,635,70],[6004,40,50,635,70,637],[40,50,635,70,637],[40,50,635,70,637],[364,50,635,70,637],[50,70,637],[67,68,7,637],[67,68,7,637],[67,68,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 37 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 37 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load37
