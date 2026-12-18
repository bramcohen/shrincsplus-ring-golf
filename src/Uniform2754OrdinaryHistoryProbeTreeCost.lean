import Uniform2754OrdinaryHistoryProbeTreeUsed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

theorem priceInterior (tot : ∑ j,v j=1) (w : Path) (lo : 36≤t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (r : ℕ) (a g : Wire → ℚ)
    (F : SetOfPaths → ℚ)
    (remaining : ∀ x ∈ all (45-t),F (paths x) =
      (a (wire x) - ∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (family t (paths x)) u)^r
      * g (wire x)) :
    (∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card * F U) =
    answers (45-t) r a g := by
  apply priced
  intro x hx
  rw [remaining x hx,used v ranks tot w lo hi hx (fun y h => keep y (selected hx h)),banCount]

theorem firstBlock :
    (∑ t ∈ Ico 36 40,(2^(45-t) - (45-t+1) + (45-t):ℕ)) = 956 := by decide +kernel

theorem secondBlock :
    (∑ t ∈ Ico 40 44,(2^(45-t) - (45-t+1) + (45-t):ℕ)) = 56 := by decide +kernel

#print axioms priceInterior
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
