import Uniform2754LightCompletePool
import Uniform2754CompleteOrdered

/-! UNTESTED. Charge the ordered size groups and the last alias
group through their existing physical upper bound. Ignore ticks
for inactive groups even when the supplied tables have padding. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
namespace CompleteInvoice

def activeTicks (i : Fin 25) (u : Ticks) : Ticks :=
  fun j k m =>
    if inRange j ∧ Sizes.possible j.val ((interiorLoad i).val+1) k m then u j k m else 0

theorem complete_of_ordered (u : Fin 25 → Ticks)
    (fees : ∀ i : Fin 25, 0 < i.val → ∀ j : Fin 44, inRange j → ∀ k m,
      Sizes.possible j.val ((interiorLoad i).val+1) k m →
      10^6 * Load.commonPrice k (interiorLoad i) *
        residualFee k ((interiorLoad i).val+1) j.val j.isLt m ≤ (u i j k m : ℚ) / 2^20)
    (room : (∑ i : Fin 25, if i = 0 then 0 else rowTicks (activeTicks i (u i))) ≤
      ∑ i, completeTicks i) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  refine complete_pooled (fun i => activeTicks i (u i)) ?_ room
  intro i hi j hj k m hm
  rw [activeTicks, if_pos ⟨hj, hm⟩]
  have inside : interior j.val := ⟨hj.1, hj.2.trans (by decide)⟩
  refine le_trans ?_ (fees i hi j hj k m hm)
  unfold charge
  exact mul_le_mul_of_nonneg_left (residualBound inside j.isLt m)
    (by unfold Load.commonPrice Load.common; positivity)

#print axioms complete_of_ordered
end CompleteInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
