import Uniform2752LargeFirstBook43
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 43` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load43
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

def capsQ : List Nat := [499, 671, 1015, 1702, 3077]
theorem caps_K : capsOf 43 Q43.K = capsQ := by decide +kernel
def thresholds : List ℕ := [173, 174, 175, 176, 177, 178, 179, 180, 182, 185, 188, 193, 198, 203, 208, 211, 213]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 43 Wave.cap43 Q43.u Q43.d).getD s 0)) = true := by
  decide +kernel
private theorem words173 : Sieve.Later.Words.complete TK 43 173 = true := by decide +kernel
private theorem words174 : Sieve.Later.Words.complete TK 43 174 = true := by decide +kernel
private theorem words175 : Sieve.Later.Words.complete TK 43 175 = true := by decide +kernel
private theorem words176 : Sieve.Later.Words.complete TK 43 176 = true := by decide +kernel
private theorem words177 : Sieve.Later.Words.complete TK 43 177 = true := by decide +kernel
private theorem words178 : Sieve.Later.Words.complete TK 43 178 = true := by decide +kernel
private theorem words179 : Sieve.Later.Words.complete TK 43 179 = true := by decide +kernel
private theorem words180 : Sieve.Later.Words.complete TK 43 180 = true := by decide +kernel
private theorem words182 : Sieve.Later.Words.complete TK 43 182 = true := by decide +kernel
private theorem words185 : Sieve.Later.Words.complete TK 43 185 = true := by decide +kernel
private theorem words188 : Sieve.Later.Words.complete TK 43 188 = true := by decide +kernel
private theorem words193 : Sieve.Later.Words.complete TK 43 193 = true := by decide +kernel
private theorem words198 : Sieve.Later.Words.complete TK 43 198 = true := by decide +kernel
private theorem words203 : Sieve.Later.Words.complete TK 43 203 = true := by decide +kernel
private theorem words208 : Sieve.Later.Words.complete TK 43 208 = true := by decide +kernel
private theorem words211 : Sieve.Later.Words.complete TK 43 211 = true := by decide +kernel
private theorem words213 : Sieve.Later.Words.complete TK 43 213 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 43) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words173, words174, words175, words176, words177, words178, words179, words180, words182, words185, words188, words193, words198, words203, words208, words211, words213, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 43 ((Wave.coverage 43 Wave.cap43 Q43.u Q43.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 43 Wave.cap43 := Wave.valid43
theorem cyclic_book : Wave.Cyclic.Book 43 Wave.cap43 Q43.u Q43.d := Wave.Cyclic.witnessed Q43.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 43 capsQ (Wave.coverage 43 Wave.cap43 Q43.u Q43.d) thresholds [[5,635,6,636,70,8],[5,635,70],[5,50,6],[5,50,6],[5,50,6],[5,50,6],[5,50,6],[5,50,6],[5,50],[40,5,50],[40,5,50],[6004,40,50,70],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[40,50,70,637],[40,50,7,70,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 43 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 43 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load43
