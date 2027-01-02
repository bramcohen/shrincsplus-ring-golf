import Uniform2752LargeFirstBook44
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 44` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load44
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

def capsQ : List Nat := [518, 694, 1045, 1748, 3155]
theorem caps_K : capsOf 44 Q44.K = capsQ := by decide +kernel
def thresholds : List ℕ := [170, 171, 172, 173, 174, 175, 176, 177, 178, 180, 183, 187, 191, 196, 201, 207, 210, 212]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 44 Wave.cap44 Q44.u Q44.d).getD s 0)) = true := by
  decide +kernel
private theorem words170 : Sieve.Later.Words.complete TK 44 170 = true := by decide +kernel
private theorem words171 : Sieve.Later.Words.complete TK 44 171 = true := by decide +kernel
private theorem words172 : Sieve.Later.Words.complete TK 44 172 = true := by decide +kernel
private theorem words173 : Sieve.Later.Words.complete TK 44 173 = true := by decide +kernel
private theorem words174 : Sieve.Later.Words.complete TK 44 174 = true := by decide +kernel
private theorem words175 : Sieve.Later.Words.complete TK 44 175 = true := by decide +kernel
private theorem words176 : Sieve.Later.Words.complete TK 44 176 = true := by decide +kernel
private theorem words177 : Sieve.Later.Words.complete TK 44 177 = true := by decide +kernel
private theorem words178 : Sieve.Later.Words.complete TK 44 178 = true := by decide +kernel
private theorem words180 : Sieve.Later.Words.complete TK 44 180 = true := by decide +kernel
private theorem words183 : Sieve.Later.Words.complete TK 44 183 = true := by decide +kernel
private theorem words187 : Sieve.Later.Words.complete TK 44 187 = true := by decide +kernel
private theorem words191 : Sieve.Later.Words.complete TK 44 191 = true := by decide +kernel
private theorem words196 : Sieve.Later.Words.complete TK 44 196 = true := by decide +kernel
private theorem words201 : Sieve.Later.Words.complete TK 44 201 = true := by decide +kernel
private theorem words207 : Sieve.Later.Words.complete TK 44 207 = true := by decide +kernel
private theorem words210 : Sieve.Later.Words.complete TK 44 210 = true := by decide +kernel
private theorem words212 : Sieve.Later.Words.complete TK 44 212 = true := by decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 44) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, words170, words171, words172, words173, words174, words175, words176, words177, words178, words180, words183, words187, words191, words196, words201, words207, words210, words212, Bool.and_self]
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 44 ((Wave.coverage 44 Wave.cap44 Q44.u Q44.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 44 Wave.cap44 := Wave.valid44
theorem cyclic_book : Wave.Cyclic.Book 44 Wave.cap44 Q44.u Q44.d := Wave.Cyclic.witnessed Q44.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 44 capsQ (Wave.coverage 44 Wave.cap44 Q44.u Q44.d) thresholds [[658,40,5,6,70,8],[658,40,5,6,70],[40,5,6,70],[40,5,635,70],[40,5,635,70],[5,635,70],[5,50,6],[5,50,6],[5,50,6],[5,50,6],[5,50],[40,5,50],[40,5,50],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[40,50,70,637],[40,50,70,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 44 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 44 loadBundle.2.2 k

#print axioms caps_K
#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load44
