import Uniform2754OrderedSlotLedger
import Uniform2754OrderedRankTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}


abbrev Listings := Census → CarrierAccept.Shape → CarrierFinite.Mask → Finset Code

def ListsAll (n g q f d : ℕ) (M : Policies) (U : Listings) :=
  ∀ (z : Lanes n) (b : Bin n),b.available g q f d M z →
    code g d b ∈ U b.P (shapeOf (CarrierSupply.binBlock g d b)) b.Y.mask

def menuCost (U : Listings) (d : ℕ) (p : Census) (σ : CarrierAccept.Shape)
    (m : CarrierFinite.Mask) :=
  ∑ c∈U p σ m,c.value d m

def tableCost (U : Listings) (j : Fin 11) (d : ℕ) (p : Census) (σ : CarrierAccept.Shape) :=
  ∑ m∈CarrierFinite.masks,WordPrice.rankTable j σ m * menuCost U d p σ m

theorem bind (j : Fin 11) (time : 4*j.val=d) (U : Listings) (covers : ListsAll n g q f d M U) :
    CarrierSupply.BinBound (n:=n) g q f d M (tableCost U j d) := by
  have slot := WordPrice.withSlots (n:=n) (g:=g) (q:=q) (f:=f) (M:=M) j time
    (fun p σ m => ledger (U p σ m) m d)
  have bound := slot (by
    intro w v τ u hu
    obtain ⟨b,⟨av,rfl,rfl⟩,rfl⟩ := mem_strips.mp hu
    exact ledgerCovers _ av (covers w b av))
  simp only [ledgerValue] at bound
  exact bound
#print axioms bind
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
