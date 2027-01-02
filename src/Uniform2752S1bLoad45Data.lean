import Uniform2752LargeFirstBook45
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 45` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load45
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

def capsQ : List Nat := [536, 716, 1075, 1794, 3233]
theorem caps_K : capsOf 45 Q45.K = capsQ := by decide +kernel
def thresholds : List ℕ := [167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 178, 181, 185, 190, 195, 200, 206, 209, 211]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 45 Wave.cap45 Q45.u Q45.d).getD s 0)) = true := by
  decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 45) = true :=
  all_cons (all_cons (all_cons (all_c4 (all_c4 (all_c4 (all_c4 all_nil))))))
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 45 ((Wave.coverage 45 Wave.cap45 Q45.u Q45.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 45 Wave.cap45 := Wave.valid45
theorem cyclic_book : Wave.Cyclic.Book 45 Wave.cap45 Q45.u Q45.d := Wave.Cyclic.witnessed Q45.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 45 capsQ (Wave.coverage 45 Wave.cap45 Q45.u Q45.d) thresholds [[5,6,8],[4,40,5,6,70],[40,5,6,70],[40,5,6,70],[40,5,70],[40,5,70],[5,635,70],[5,635,70],[5,635,70],[5,50,6],[5,50,6],[5,50],[40,5,50],[40,5,50],[40,50,70],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[40,50,70,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 45 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 45 loadBundle.2.2 k

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load45
