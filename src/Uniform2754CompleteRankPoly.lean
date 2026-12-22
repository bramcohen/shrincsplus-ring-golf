import Uniform2754CompleteRankSupport
import Uniform2754CompleteRankVector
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

/-- The rank polynomial includes exactly two ordered run lists and the
prescribed survivor count. Unused coordinates are padded by dark runs. -/
def rankPoly (n d : ℕ) (σ : CarrierAccept.Shape) (m : Mask) : Polynomial RankWord where
  support := rankSupport σ
  coeff w := (rankBody n m w).ranks d / σ.2.1.factorial
  nn _ _ := div_nonneg (ranks_nn _ _) (Nat.cast_nonneg _)

theorem rankCovered (n g q f d : ℕ) (M : Policies) (z : Lanes n) (p : Census)
    (σ : CarrierAccept.Shape) (t : Colors.Strip) (h : t ∈ strips g q f d M z p σ) :
    runs (rankKey t) ∈ (rankPoly n d σ t.mask).support ∧
    rankFee σ (rankKey t) ≤ (rankPoly n d σ t.mask).coeff (runs (rankKey t)) := by
  refine ⟨rankSupport_mem h,le_of_eq ?_⟩
  exact congrArg (fun a : ℚ => a / σ.2.1.factorial) (rankBody_eq h)

theorem withRank (n g q f d : ℕ) (M : Policies)
    (L : Census → CarrierAccept.Shape → Mask → Polynomial SlotWord)
    (hl : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
      slots (slotKey t) ∈ (L p σ t.mask).support ∧
      slotFee (slotKey t) ≤ (L p σ t.mask).coeff (slots (slotKey t))) :
    BinBound (n:=n) g q f d M
      (fun p σ => ∑ m ∈ masks, (rankPoly n d σ m).value * (L p σ m).value) :=
  polynomial_bound n g q f d M (rankPoly n d) L (rankCovered n g q f d M) hl

#print axioms withRank

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
