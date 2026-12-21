import Uniform2754T2Sources
import Uniform2754LightFirstRows
/-!
UNTESTED (not built by the author).

The two b7 source premises of the T2 chain, reduced to their rowwise content.  `terminalSource_of_rows` proves
`Sources.TerminalSource q L` from a rowwise bound `rowTerm x <= g x` of the normalized row price on the valid rows and
the digit condition `3999 * ceil (2^144 * sum of g) <= L`; `firstSource_of_rows` proves `Sources.FirstSource q L` the
same way from `rowTermAt` at the first-payment point and `ceil (2^144 * sum of g) <= L`.  The remaining obligation of
each is the rowwise bound against the packed menu data (tails included in `g`).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1500000

namespace Sources

theorem terminalSource_of_rows (q : ℕ) (L : Bool → Window → ℕ) (g : Fin 3 → Bool → Window → ℕ → ℚ)
    (hrow : ∀ i h w, domain q w → ∀ x ∈ range ((q+1)^2), w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q →
      rowTerm gridUnit i q h w x ≤ g i h w x)
    (hL : ∀ i h w, domain q w →
      3999 * ⌈(2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then g i h w x else 0)⌉₊ ≤ L h w) :
    TerminalSource q L := by
  intro i h w hd
  have hU : 0 < rowUnit gridUnit q := by
    unfold rowUnit gridUnit
    positivity
  exact terminal_of_rows _ _ _ hU _
    (fourFast_le_rows gridUnit i q h true w (g i h w) (hrow i h w hd)) (hL i h w hd)

theorem firstSource_of_rows (q : ℕ) (L : Window → ℕ) (g : Fin 3 → Window → ℕ → ℚ)
    (hrow : ∀ i w, domain q w → ∀ x ∈ range ((q+1)^2), w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q →
      rowTermAt gridUnit i q false true w x ≤ g i w x)
    (hL : ∀ i w, domain q w →
      ⌈(2 : ℚ)^144 * ∑ x ∈ range ((q+1)^2),
        (if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then g i w x else 0)⌉₊ ≤ L w) :
    FirstSource q L := by
  intro i w hd
  have hU : 0 < rowUnit gridUnit q := by
    unfold rowUnit gridUnit
    positivity
  exact first_of_rows _ _ _ hU _
    (fastSum_le_rows gridUnit i q false true w (g i w) (hrow i w hd)) (hL i w hd)

#print axioms terminalSource_of_rows
#print axioms firstSource_of_rows
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
