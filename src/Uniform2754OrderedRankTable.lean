import Uniform2754OrderedTwoPools
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

def rankTable (σ : CarrierAccept.Shape) (m : CarrierFinite.Mask) :=
  avg (maskSum j σ m.toFinset) / (σ.2.1.factorial:ℚ)

theorem rankTableEq (σ : CarrierAccept.Shape) (m : CarrierFinite.Mask) :
    (rankPoly j σ m).value = rankTable j σ m := by
  change (∑ W∈wordSet σ,rankCoeff j σ m W) = _
  unfold rankCoeff rankTable wordRank avg
  rw [←sum_div]
  congr 1
  simp only [div_mul_eq_mul_div,sum_mul]
  rw [←sum_div,sum_comm]
  simp_rw [maskEq]

theorem withSlots (time : 4*j.val=d)
    (L : Census → CarrierAccept.Shape → CarrierFinite.Mask → CarrierFinite.Polynomial SlotWord)
    (hl : ∀ (z : Lanes n) p σ t,t∈strips g q f d M z p σ →
      slots (slotKey t) ∈ (L p σ t.mask).support ∧
      slotFee (slotKey t) ≤ (L p σ t.mask).coeff (slots (slotKey t))) :
    CarrierSupply.BinBound (n:=n) g q f d M
      (fun p σ => ∑ m∈CarrierFinite.masks,rankTable j σ m * (L p σ m).value) := by
  simp_rw [←rankTableEq]
  exact polynomial_bound n g q f d M (rankPoly j) L (fun _ _ _ _ ht => rankBound j time ht) hl

#print axioms withSlots
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
