import Uniform2752LargeFirstBook40
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 40` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load40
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

def capsQ : List Nat := [448, 608, 928, 1568, 2847]
theorem caps_K : capsOf 40 Q40.K = capsQ := by decide +kernel
def thresholds : List ℕ := [180, 181, 182, 183, 184, 185, 186, 187, 190, 193, 197, 202, 206, 211, 214, 216]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 40 Wave.cap40 Q40.u Q40.d).getD s 0)) = true := by
  decide +kernel
private theorem words180 : Sieve.Later.Words.complete TK 40 180 = true := by decide +kernel
private theorem words181 : Sieve.Later.Words.complete TK 40 181 = true := by decide +kernel
private theorem words182 : Sieve.Later.Words.complete TK 40 182 = true := by decide +kernel
private theorem words183 : Sieve.Later.Words.complete TK 40 183 = true := by decide +kernel
private theorem words184 : Sieve.Later.Words.complete TK 40 184 = true := by decide +kernel
private theorem words185 : Sieve.Later.Words.complete TK 40 185 = true := by decide +kernel
private theorem words186 : Sieve.Later.Words.complete TK 40 186 = true := by decide +kernel
private theorem words187 : Sieve.Later.Words.complete TK 40 187 = true := by decide +kernel
private theorem words190 : Sieve.Later.Words.complete TK 40 190 = true := by decide +kernel
private theorem words193 : Sieve.Later.Words.complete TK 40 193 = true := by decide +kernel
private theorem words197 : Sieve.Later.Words.complete TK 40 197 = true := by decide +kernel
private theorem words202 : Sieve.Later.Words.complete TK 40 202 = true := by decide +kernel
private theorem words206 : Sieve.Later.Words.complete TK 40 206 = true := by decide +kernel
private theorem words211 : Sieve.Later.Words.complete TK 40 211 = true := by decide +kernel
private theorem words214 : Sieve.Later.Words.complete TK 40 214 = true := by decide +kernel
private theorem words216 : Sieve.Later.Words.complete TK 40 216 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 40) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words180, words181, words182, words183, words184, words185, words186, words187, words190, words193, words197, words202, words206, words211, words214, words216, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 40 ((Wave.coverage 40 Wave.cap40 Q40.u Q40.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 40 Wave.cap40 := Wave.valid40
theorem cyclic_book : Wave.Cyclic.Book 40 Wave.cap40 Q40.u Q40.d := Wave.Cyclic.witnessed Q40.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 40 capsQ (Wave.coverage 40 Wave.cap40 Q40.u Q40.d) thresholds [[6,78,8],[5,50,698,59,707,6,78,70,8],[5,50,59],[40,5,50,707],[40,49,5,50,707],[40,49,5,50,707],[40,49,5,50,698,707],[40,5,50,698,707],[40,5,50,698,707],[6004,40,50,698,635,70],[40,50,635,70,637],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[712,67,68,7],[67,68,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 40 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 40 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load40
