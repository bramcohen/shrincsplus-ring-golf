import Uniform2754CompleteSlotSupport
import Uniform2754CompletePolicy
import Uniform2754CompleteRankPoly
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-- The slot polynomial is independent of lane labels. -/
def slotPoly (g q f d : ℕ) (M : Policies) (p : Census) (σ : CarrierAccept.Shape)
    (m : Mask) : Polynomial SlotWord where
  support := slotSupport g q f d M p σ m
  coeff w := max (markerPrice d g m w) 0
  nn _ _ := le_max_right _ _

def wordMenu (n g q f : ℕ) (M : Policies) (d : ℕ) (p : Census) (σ : CarrierAccept.Shape) :=
  ∑ m ∈ masks, (rankPoly n d σ m).value * (slotPoly g q f d M p σ m).value

theorem wordBound (n g q f d : ℕ) (M : Policies) :
    BinBound (n:=n) g q f d M (wordMenu n g q f M d) := by
  apply withRank n g q f d M (slotPoly g q f d M)
  intro z p σ t ht
  exact ⟨slotSupport_mem ht,(markerPrice_eq ht).le.trans (le_max_left _ _)⟩

/-- The exact policy used by all complete tiers. -/
def completeMenu (n q f : ℕ) := wordMenu n CompletePolicy.defaultBudget q f
  (CompletePolicy.defaultPolicy q)

theorem completeBound (n q f d : ℕ) :
    BinBound (n:=n) CompletePolicy.defaultBudget q f d (CompletePolicy.defaultPolicy q)
      (completeMenu n q f d) :=
  wordBound _ _ _ _ _ _

#print axioms completeBound

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
