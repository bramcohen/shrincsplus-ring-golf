import Uniform2754LightSourceFinal
import Uniform2754LightDigitCeil
/-!
UNTESTED (not built by the author).

The b7 sources with the digit conditions as plain comparisons: `TerminalSource q L` from
`2^144 * (sum of rowRHS over valid rows) <= L h w / 3999`, and `FirstSource q L` from
`2^144 * (sum of rowRHS over valid rows) <= L w`, with the fee table `cachedUpper` and `F = feeDen q`.  Premise
`0 < feeDen q` stays an argument.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1500000

namespace Sources

theorem terminalSource_of_compare (q : ℕ) (L : Bool → Window → ℕ) (hF : 0 < feeDen q)
    (hL : ∀ i h w, domain q w →
      (2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
          rowRHS gridUnit i q h false w x (feeDen q)
            (fun z d s m r => cachedUpper gridUnit q d z s m r) else 0) ≤ ((L h w / 3999 : ℕ) : ℚ)) :
    TerminalSource q L :=
  terminalSource_of_cached_le q L hF
    (fun i h w hd => LightDigitCeil.terminal_digit _ _ (hL i h w hd))

theorem firstSource_of_compare (q : ℕ) (L : Window → ℕ) (hF : 0 < feeDen q)
    (hL : ∀ i w, domain q w →
      (2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
          rowRHS gridUnit i q false true w x (feeDen q)
            (fun z d s m r => cachedUpper gridUnit q d z s m r) else 0) ≤ (L w : ℚ)) :
    FirstSource q L :=
  firstSource_of_cached_le q L hF
    (fun i w hd => LightDigitCeil.first_digit _ _ (hL i w hd))

#print axioms terminalSource_of_compare
#print axioms firstSource_of_compare
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
