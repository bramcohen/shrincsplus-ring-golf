import Uniform2754CompleteInverse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

def candidateRows (d : ℕ) (p z : Rolling.Census) :=
  (choices (decide (d=32)) p z).filter fun σ => shapeValid σ

theorem sparseEntry (n d : ℕ) (W : Rolling.Census → CarrierAccept.Shape → ℚ)
    (p z : Rolling.Census) :
    Rolling.entry ((binTable n W).step d) p z ≤
      ∑ σ ∈ candidateRows d p z, rowPay d W p z σ := by
  apply sparseRows
  · intro σ m u
    have v := shapesValid m
    exact mem_filter.mpr ⟨choicesCover _ p z σ v (right_ne_zero_of_mul u),v⟩
  exact fun _ h => (mem_filter.mp h).2

def sparseRoll (d : ℕ) (W : Rolling.Census → CarrierAccept.Shape → ℚ)
    (T : Rolling.Table) (P : Finset Rolling.Census) (z : Rolling.Census) :=
  ∑ p ∈ P, T p * ∑ σ ∈ candidateRows d p z, rowPay d W p z σ

theorem sparseRoll_cap (n d : ℕ) (W : Rolling.Census → CarrierAccept.Shape → ℚ)
    (T : Rolling.Table) (P : Finset Rolling.Census) (z : Rolling.Census)
    (nn : Rolling.good T) (listed : ∀ p : Rolling.Census, p.load ≤ z.load → T p ≠ 0 → p ∈ P)
    (hp : ∀ p ∈ P, p.load ≤ n) :
    Rolling.roll ((binTable n W).step d) T z ≤ sparseRoll d W T P z := by
  let S := (binTable n W).step d
  have ss : P ⊆ S.source := fun p h => List.mem_toFinset.mpr (memCensuses (hp p h))
  have eq : Rolling.roll S T z = ∑ p ∈ P, T p * Rolling.entry S p z := by
    symm
    refine sum_subset ss ?_
    intro p h u
    by_cases l : p.load ≤ z.load
    · exact mul_eq_zero_of_left (Classical.byContradiction fun ne => u (listed p l ne)) _
    rw [Rolling.entryZero S h z (lt_of_not_ge l),mul_zero]
  rw [eq]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sparseEntry n d W p z) (nn p)

#print axioms sparseRoll_cap

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
