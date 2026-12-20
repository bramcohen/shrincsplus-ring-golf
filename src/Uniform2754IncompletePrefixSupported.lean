import Uniform2754IncompletePrefixEnumerate
import Uniform2754IncompletePrefixMinAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout

def supported (m q L : ℕ) :=
  (enumerate q L).filter fun o => ∀ z ∈ o.pattern.route, m ≤ z.1

theorem supportedCover (j : Fin 44) (k : Fin 3) (L q : ℕ) {m : ℕ}
    (small : m ≤ minAge k (j.val+1)) :
    Covers j k L q (supported m q L) := by
  intro d
  exact mem_filter.mpr ⟨covered j k L q d,fun z hz => small.trans (markAge d z hz)⟩

#print axioms supportedCover
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
