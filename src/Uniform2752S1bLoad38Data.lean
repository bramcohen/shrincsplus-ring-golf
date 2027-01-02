import Uniform2752LargeFirstBook38
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 38` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load38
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

def capsQ : List Nat := [417, 569, 872, 1480, 2696]
theorem caps_K : capsOf 38 Q38.K = capsQ := by decide +kernel
def thresholds : List ℕ := [185, 186, 187, 188, 189, 190, 191, 193, 196, 200, 204, 209, 214, 216, 218]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 38 Wave.cap38 Q38.u Q38.d).getD s 0)) = true := by
  decide +kernel
private theorem words185 : Sieve.Later.Words.complete TK 38 185 = true := by decide +kernel
private theorem words186 : Sieve.Later.Words.complete TK 38 186 = true := by decide +kernel
private theorem words187 : Sieve.Later.Words.complete TK 38 187 = true := by decide +kernel
private theorem words188 : Sieve.Later.Words.complete TK 38 188 = true := by decide +kernel
private theorem words189 : Sieve.Later.Words.complete TK 38 189 = true := by decide +kernel
private theorem words190 : Sieve.Later.Words.complete TK 38 190 = true := by decide +kernel
private theorem words191 : Sieve.Later.Words.complete TK 38 191 = true := by decide +kernel
private theorem words193 : Sieve.Later.Words.complete TK 38 193 = true := by decide +kernel
private theorem words196 : Sieve.Later.Words.complete TK 38 196 = true := by decide +kernel
private theorem words200 : Sieve.Later.Words.complete TK 38 200 = true := by decide +kernel
private theorem words204 : Sieve.Later.Words.complete TK 38 204 = true := by decide +kernel
private theorem words209 : Sieve.Later.Words.complete TK 38 209 = true := by decide +kernel
private theorem words214 : Sieve.Later.Words.complete TK 38 214 = true := by decide +kernel
private theorem words216 : Sieve.Later.Words.complete TK 38 216 = true := by decide +kernel
private theorem words218 : Sieve.Later.Words.complete TK 38 218 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 38) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words185, words186, words187, words188, words189, words190, words191, words193, words196, words200, words204, words209, words214, words216, words218, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 38 ((Wave.coverage 38 Wave.cap38 Q38.u Q38.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 38 Wave.cap38 := Wave.valid38
theorem cyclic_book : Wave.Cyclic.Book 38 Wave.cap38 Q38.u Q38.d := Wave.Cyclic.witnessed Q38.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 38 capsQ (Wave.coverage 38 Wave.cap38 Q38.u Q38.d) thresholds [[6,78,70,79,8],[40,5,50,698,59,707,6,70],[40,49,5,50,698,707],[40,49,5,50,698,707],[40,49,5,50,698,707],[40,50,698,707],[40,50,698,707],[6004,40,50,698,635,70],[40,50,635,70,637],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[712,67,68,7],[67,68,7,637],[67,68,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 38 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 38 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load38
