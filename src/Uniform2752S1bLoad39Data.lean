import Uniform2752LargeFirstBook39
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bEvalGen2752

/-! `C5+.2` load-slab data for `q = 39` (all 3 widths `k = 0, 1, 2`), regenerated via `eval%`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load39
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

def capsQ : List Nat := [433, 589, 901, 1524, 2771]
theorem caps_K : capsOf 39 Q39.K = capsQ := by decide +kernel
def thresholds : List ℕ := [183, 184, 185, 186, 187, 188, 189, 192, 195, 199, 203, 208, 213, 215, 217]
private theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage 39 Wave.cap39 Q39.u Q39.d).getD s 0)) = true := by
  decide +kernel
private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK 39) = true :=
  all_cons (all_cons (all_cons (all_c4 (all_c4 (all_c4 all_nil)))))
theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK 39 ((Wave.coverage 39 Wave.cap39 Q39.u Q39.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))
theorem wave_valid : Wave.valid 39 Wave.cap39 := Wave.valid39
theorem cyclic_book : Wave.Cyclic.Book 39 Wave.cap39 Q39.u Q39.d := Wave.Cyclic.witnessed Q39.scans_ok

set_option maxHeartbeats 40000000 in
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.EvalGen.FastLit in
private def loadBundle : LoadBundle := eval%
  buildLoadBundle 39 capsQ (Wave.coverage 39 Wave.cap39 Q39.u Q39.d) thresholds [[5,50,698,59,707,6,78,70,8],[40,5,50,698,59,707,6],[40,49,5,50,698,707],[40,49,5,50,698,707],[40,5,50,698,707],[40,5,50,698,707],[40,5,50,698,707],[6004,40,50,698,707,635],[6004,40,50,635,70,637],[40,50,635,70,637],[40,50,635,70,637],[40,50,70,637],[712,67,68,7],[67,68,7,637],[67,68,7,637]]

def slotSplits : List (List (List (Nat × Nat))) := loadBundle.1
def fronts : List Nat := loadBundle.2.1
def cellDataOf (k : Fin 3) : CellData := cellDataFrom fronts loadBundle.2.2 k
def earlyOf (k : Fin 3) : List Retained.Compact.Item := earlyFrom 39 loadBundle.2.2 k
def middleOf (k : Fin 3) : List Retained.Compact.Item := middleFrom 39 loadBundle.2.2 k

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load39
