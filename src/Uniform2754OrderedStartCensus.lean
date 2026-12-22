import Uniform2754OrderedStartCharge
import Uniform2754HighEndpointCensusRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start

open Reentry.Uniform2754.HighSource.LateCount.Full (massCensus censusRow censusRowNN classReviewCell reviewScale)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link (reviewProjected)

/-- Weight the census at the active load, without moving it to an endpoint. -/
def startMoment {k : Fin 3} {n j : ℕ} (a : Active k n) (hj : j < 26) (d : ℕ) :=
  commonPrice k n *
    censusRow k (by have := a.1; omega : 0 < n) (by omega : j < 44) d

theorem terminal {k : Fin 3} {n j : ℕ} (a : Active k n) (hj : j < 26)
    (m : Fin 9) (T : ℚ) (M : ℕ → ℚ)
    (row : ∀ d ≤ n, startMoment a hj d ≤ T * M d) :
    commonPrice k n * piece k n j m ≤ reviewProjected T M n j (m.val+3) := by
  have lo : 0 < n := by have := a.1; omega
  have upper : n ≤ 77 := by
    have hi := a.2
    unfold edgeCut at hi
    split_ifs at hi <;> omega
  have high : j < 44 := by omega
  obtain ⟨I,s,v,cover,bound⟩ := massCensus k lo high
  have cell := classReviewCell m upper (by omega : j ≤ 34) s v cover
    (censusRow k lo high) bound (fun d _ => censusRowNN k lo high d)
  exact (mul_le_mul_of_nonneg_left cell
    (by unfold commonPrice Load.common; positivity : 0 ≤ commonPrice k n)).trans
      (reviewScale (commonPrice k n) T (censusRow k lo high) M (m.val+3) row)

theorem terminalEight {k : Fin 3} {n j : ℕ} (a : Active k n) (hj : j < 26)
    (T : ℚ) (M : ℕ → ℚ) (row : ∀ d ≤ n, startMoment a hj d ≤ T * M d)
    (cost : reviewProjected T M n j 11 ≤
      (_root_.Uniform2754.PriceBridge.Deep.Start.ticks k n j 8 : ℚ) / 2^20) :
    commonPrice k n * piece k n j 8 ≤
      (_root_.Uniform2754.PriceBridge.Deep.Start.ticks k n j 8 : ℚ) / 2^20 :=
  (terminal a hj 8 T M row).trans cost

#print axioms terminal
#print axioms terminalEight

end Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
