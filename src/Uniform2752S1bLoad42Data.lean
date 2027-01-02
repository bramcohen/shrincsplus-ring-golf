import Uniform2752LargeFirstBook42
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 42` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load42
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

def capsQ : List Nat := [482, 650, 986, 1657, 3001]
theorem caps_K : capsOf 42 Q42.K = capsQ := by decide +kernel
def thresholds : List ℕ := [175, 176, 177, 178, 179, 180, 181, 182, 184, 186, 190, 194, 199, 204, 209, 212, 214]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 42 Wave.cap42 Q42.u Q42.d).getD s 0)) = true := by
  decide +kernel
private theorem words175 : Sieve.Later.Words.complete TK 42 175 = true := by decide +kernel
private theorem words176 : Sieve.Later.Words.complete TK 42 176 = true := by decide +kernel
private theorem words177 : Sieve.Later.Words.complete TK 42 177 = true := by decide +kernel
private theorem words178 : Sieve.Later.Words.complete TK 42 178 = true := by decide +kernel
private theorem words179 : Sieve.Later.Words.complete TK 42 179 = true := by decide +kernel
private theorem words180 : Sieve.Later.Words.complete TK 42 180 = true := by decide +kernel
private theorem words181 : Sieve.Later.Words.complete TK 42 181 = true := by decide +kernel
private theorem words182 : Sieve.Later.Words.complete TK 42 182 = true := by decide +kernel
private theorem words184 : Sieve.Later.Words.complete TK 42 184 = true := by decide +kernel
private theorem words186 : Sieve.Later.Words.complete TK 42 186 = true := by decide +kernel
private theorem words190 : Sieve.Later.Words.complete TK 42 190 = true := by decide +kernel
private theorem words194 : Sieve.Later.Words.complete TK 42 194 = true := by decide +kernel
private theorem words199 : Sieve.Later.Words.complete TK 42 199 = true := by decide +kernel
private theorem words204 : Sieve.Later.Words.complete TK 42 204 = true := by decide +kernel
private theorem words209 : Sieve.Later.Words.complete TK 42 209 = true := by decide +kernel
private theorem words212 : Sieve.Later.Words.complete TK 42 212 = true := by decide +kernel
private theorem words214 : Sieve.Later.Words.complete TK 42 214 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 42) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words175, words176, words177, words178, words179, words180, words181, words182, words184, words186, words190, words194, words199, words204, words209, words212, words214, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 42 ((Wave.coverage 42 Wave.cap42 Q42.u Q42.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 42 Wave.cap42 := Wave.valid42
theorem cyclic_book : Wave.Cyclic.Book 42 Wave.cap42 Q42.u Q42.d := Wave.Cyclic.witnessed Q42.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 42 capsQ (Wave.coverage 42 Wave.cap42 Q42.u Q42.d) thresholds [[50,59,6,78,8],[5,50,59,6,70],[5,50,6],[5,50,6],[5,50,6],[5,50,6],[5,50,6],[40,5,50],[40,49,5,50],[40,5,50],[40,5,50],[6004,40,50,635,70],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[40,50,7,70,637],[712,67,68,7]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 42 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 42 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load42
