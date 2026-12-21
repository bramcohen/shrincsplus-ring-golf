import Uniform2754LightFirstRows
import Uniform2754LightContractedBound
import Uniform2754LightRowBound
import Uniform2754LightRowTerm
/-!
UNTESTED (not built by the author).

Rowwise bound of the b7 first-payment source (any flags `h`, `j`): for a valid row `x` of window `w`, `rowTermAt x` is at most
`unpack * T / (4096^(E+L) * (8 * 23120^(k+E+L+1) * R) * F)`, where `T` is the sum over `r < 5` of the weighted upper
table `U` (`cached * F <= U` entrywise; with `F = feeDen q`, `U = cachedUpper`, `T` is w2s `sum_r V_r`).
No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

set_option exponentiation.threshold 1500000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000

open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank

namespace Later

theorem rowTermAt_le (R : ℕ) (hR : 0 < R) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (x F : ℕ) (hF : 0 < F)
    (U : Fin 4 → ℕ → Mask → ℕ → ℕ)
    (hU : ∀ d s m r, WideFinal.cached R q d (WideFinal.advance w (x%(q+1)) (x/(q+1))) s m r * F ≤ U d s m r) :
    rowTermAt R i q h j w x ≤
      (_root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
          (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) x : ℚ) *
        ((∑ r ∈ range 5, ∑ d : Fin 4,
          ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then (x/(q+1)) else (x%(q+1))) + 1),
            ∑ m ∈ Paired.Duty.selected d h j with (Partial.due h d m).card = r,
              WideFinal.weight 5 (Event.width i) w.k (fun t : Bool => if t then (x/(q+1)) else (x%(q+1))) q
                (q - (WideFinal.advance w (x%(q+1)) (x/(q+1))).k) ((x%(q+1))+(x/(q+1))) s
                (Partial.due h d m) m * U d s m r : ℕ) : ℚ) /
        (((4096^((x%(q+1))+(x/(q+1))) : ℕ) : ℚ) *
          ((8 * 23120^(w.k+(x%(q+1))+(x/(q+1))+1) * R : ℕ) : ℚ) * (F : ℚ)) := by
  have hc := WideFinal.contracted_le_rows 5 R i q h j w (x%(q+1)) (x/(q+1)) F U hU
  have key := LightRowBound.row_le
    (_root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
      (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) x)
    (4096^((x%(q+1))+(x/(q+1)))) (∑ d : Fin 4, WideFinal.contracted 5 R i q d h j w (x%(q+1)) (x/(q+1)))
    (8 * 23120^(w.k+(x%(q+1))+(x/(q+1))+1) * R) F _ (by positivity) (by positivity) hF hc
  unfold rowTermAt
  push_cast at key ⊢
  exact key

#print axioms rowTermAt_le
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
