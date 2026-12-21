import Uniform2754T2Sources
import Uniform2754LightSourceUpper
/-!
UNTESTED (not built by the author).

The b7 sources against the fee upper bound of the T2 sources file: `terminalSource_of_cached_le` and
`firstSource_of_cached_le` instantiate `terminalSource_of_upper` / `firstSource_of_upper` with `F = feeDen q`,
`U = cachedUpper` and `cached_le`.  The remaining premises are the positivity of `feeDen q` and the digit condition.
No `sorry`.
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

theorem terminalSource_of_cached_le (q : ℕ) (L : Bool → Window → ℕ) (hF : 0 < feeDen q)
    (hL : ∀ i h w, domain q w →
      3999 * ⌈(2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
          rowRHS gridUnit i q h false w x (feeDen q)
            (fun z d s m r => cachedUpper gridUnit q d z s m r) else 0)⌉₊ ≤ L h w) :
    TerminalSource q L :=
  terminalSource_of_upper q L (feeDen q) hF (fun z d s m r => cachedUpper gridUnit q d z s m r)
    (fun z d s m r => cached_le gridUnit q d z s m r) hL

theorem firstSource_of_cached_le (q : ℕ) (L : Window → ℕ) (hF : 0 < feeDen q)
    (hL : ∀ i w, domain q w →
      ⌈(2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
          rowRHS gridUnit i q false true w x (feeDen q)
            (fun z d s m r => cachedUpper gridUnit q d z s m r) else 0)⌉₊ ≤ L w) :
    FirstSource q L :=
  firstSource_of_upper q L (feeDen q) hF (fun z d s m r => cachedUpper gridUnit q d z s m r)
    (fun z d s m r => cached_le gridUnit q d z s m r) hL

#print axioms terminalSource_of_cached_le
#print axioms firstSource_of_cached_le
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
