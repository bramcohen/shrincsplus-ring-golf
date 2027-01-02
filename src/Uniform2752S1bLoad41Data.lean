import Uniform2752LargeFirstBook41
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 41` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load41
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

def capsQ : List Nat := [465, 628, 956, 1612, 2923]
theorem caps_K : capsOf 41 Q41.K = capsQ := by decide +kernel
def thresholds : List ℕ := [178, 179, 180, 181, 182, 183, 184, 186, 188, 192, 196, 200, 205, 210, 213, 215]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 41 Wave.cap41 Q41.u Q41.d).getD s 0)) = true := by
  decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 41) = true :=
  all_c4 (all_c4 (all_c4 (all_c4 all_nil)))
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 41 ((Wave.coverage 41 Wave.cap41 Q41.u Q41.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 41 Wave.cap41 := Wave.valid41
theorem cyclic_book : Wave.Cyclic.Book 41 Wave.cap41 Q41.u Q41.d := Wave.Cyclic.witnessed Q41.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 41 capsQ (Wave.coverage 41 Wave.cap41 Q41.u Q41.d) thresholds [[5,50,59,707,6,78,70,8],[5,50,59,6],[5,50,6],[5,50,6],[40,5,50],[40,49,5,50],[40,49,5,50],[40,49,5,50],[40,5,50,707],[6004,40,50,698],[40,50,635,70,637],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[712,67,68,7],[67,68,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 41 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 41 loadBundle.2.2 k

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load41
