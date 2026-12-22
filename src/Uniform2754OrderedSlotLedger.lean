import Uniform2754OrderedSlotSign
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

variable (U : Finset Code) (m : CarrierFinite.Mask)

def byWord (s : ℕ) (w : SlotWord) :=
  ∑ c∈U.filter (fun c => c.word=w),c.value s m

def ledger (s : ℕ) : CarrierFinite.Polynomial SlotWord :=
  ⟨U.image Code.word,byWord U m s,fun _ _ => sum_nonneg fun c _ => c.nn _ _⟩

theorem ledgerValue (s : ℕ) : (ledger U m s).value = ∑ c∈U,c.value s m := by
  have sub : ∀ c∈U,c.word∈U.image Code.word := fun c hc => mem_image_of_mem _ hc
  exact sum_fiberwise_of_maps_to sub _

theorem ledgerCovers {b : Bin n} (av : b.available g q f d M z) (hit : code g d b ∈ U) :
    let t := stripOf g d z b
    slots (slotKey t) ∈ (ledger U t.mask d).support ∧
      slotFee (slotKey t) ≤ (ledger U t.mask d).coeff (slots (slotKey t)) := by
  dsimp only
  rw [codePrice av,←codeWord]
  refine ⟨mem_image_of_mem _ hit,?_⟩
  exact single_le_sum (f:=fun c : Code => c.value d b.Y.mask) (fun c _ => c.nn _ _)
    (mem_filter.mpr ⟨hit,rfl⟩)

#print axioms ledgerCovers
#print axioms ledgerValue
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
