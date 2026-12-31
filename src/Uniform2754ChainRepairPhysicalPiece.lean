import Uniform2754HighSourceOrbitClasses
import Uniform2754HighSourcePartition
/-!
The class span and class price of the physical forest, on their own (danieljperry-c1).

`span`, `span_le` and `piece` are moved verbatim from `Uniform2754ChainRepairPhysicalClasses.lean`
(same namespace, same names, same bodies), which imports this module and keeps every theorem.
They depend only on `completeClass` and `occurrenceCost`, whose closure is light; the rest of
`Classes` reaches the ChainRepairRow modules, which need more than 12 GiB each.  With this split,
`Uniform2754ChainLateProofDefs` builds on a small machine.

All proofs are explicit.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open scoped Classical
noncomputable section

namespace Forest.Physical
open Return.OrbitBill

def span (j : ℕ) := min 11 (45-j)
theorem span_le (j : ℕ) : span j ≤ 11 := min_le_left ..

def piece (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  occurrenceCost (completeClass j (span j) (span_le j) m) k n

end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
