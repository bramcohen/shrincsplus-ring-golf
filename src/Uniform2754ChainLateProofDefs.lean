import Uniform2754ChainRepairPhysicalPiece
/-!
The Late cell split, definitions only (danieljperry-c1, at primary's request).

These are the definitions of `Uniform2754ChainLateProofSplit.lean` and `needsProjection` of
`Uniform2754ChainLateProofZero.lean`, moved verbatim (same namespace, same names, same bodies) so
that they no longer import `Uniform2754ChainLateProof` and with it `Uniform2754ChainLateProofTicks`.
`Split` and `Zero` import this module and keep every theorem.  It imports only
`Uniform2754ChainRepairPhysicalPiece` (where `span` and `piece` now live, moved verbatim out of
`Uniform2754ChainRepairPhysicalClasses`).  The point is the import closure:
work that needs only these definitions, such as the projected reduction against the census input,
now builds without the Load Stage1 and ChainRepairRow modules that need more than 12 GiB each.

Complete definitions.  No theorems.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open scoped Classical
noncomputable section

/-- Dates are zero-based. The ninth class groups sizes at least eleven.
At date 40 this class gets folded into the ordered calculation. -/
def ordered (j : Fin 44) (m : Fin 9) : Prop :=
  40 ≤ j.val ∨ m.val + 3 ≤ if j.val ≤ 35 then min 10 (43-j.val) else 10

def scale (k : Fin 3) (i : Fin 28) := Load.commonPrice k i * 10^6 * 2^20
def part (j : Fin 44) (k : Fin 3) (i : Fin 28) (m : Fin 9) :=
  scale k i * Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k (i.val+1) j.val m
def direct (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  ∑ m : Fin 9, if ordered j m then part j k i m else 0
def projected (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  ∑ m : Fin 9, if ordered j m then 0 else part j k i m
def incomplete (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
  if j.val < 34 then scale k i * occurrenceCost (partialAt j.val 11) k (i.val+1) else 0

def needsProjection (j : Fin 44) (i : Fin 28) :=
  j.val < 40 ∧ (if j.val ≤ 34 then 10 else if j.val = 35 then 9 else 11) ≤ i.val + 1

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
