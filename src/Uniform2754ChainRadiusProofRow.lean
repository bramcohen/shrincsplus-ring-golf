import Uniform2754ChainRadiusProofCase
import Uniform2754ChainRadiusProofLite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Pilot
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open RankPacking
theorem rootRates (u : ℕ) :
    rankPrice u ∅ 1 0 0 0 = 343502 / 65610000 ∧
    rankPrice u ∅ 1 0 0 1 = 13095 / 65610000 := by
  have A := rootEq u 0 ∅
  have B := rootEq u 1 ∅
  have e : masksEquiv ∅ = fun _ => false := by funext i;simp [masksEquiv]
  have size : Fintype.card Target = 2025 := by rw [Fintype.card_fin];rfl
  rw [e,rawZero] at A
  rw [e,rawOne] at B
  norm_num [rankDen,size] at A B
  constructor <;> linarith

theorem noExcess (u j : ℕ) (hj : 1 < j) : rankPrice u ∅ 1 0 0 j = 0 := by
  rw [rankPriceExact]
  have e (a : Target) (x : Masks.Mask) : Assignment.coeff (rankFactors u a x 1 0 0) j = 0 :=
    Assignment.vanished _ _ (by simpa [rankFactors] using hj)
  simp [e,avg]

theorem payFirst (u : ℕ) :
    priceRow u 0 {0} startG choiceR ∅ 0 * 2^180 ≤
      (888206340657799846635310695105728636:ℚ) := by
  have eq := reachedDot (m:={0}) u ∅ dom
    (emptyReached (tenFrequency 0 startG choiceR) ten) (by exact Nat.zero_lt_succ 25)
  change priceRow u 0 {0} startG choiceR ∅ 0 =
    ∑ j ∈ range 4, rankPrice u ∅ (Cohorts.live afterT).card 0 0 j *
      menuPrice 0 {0} startG choiceR ∅ 0 j at eq
  rw [eq,live_eq]
  norm_num [sum_range_succ,(rootRates u).1,(rootRates u).2,
    noExcess u 2 (by decide),noExcess u 3 (by decide)]
  have A := menuBound 0 (by decide)
  have B := menuBound 1 (by decide)
  norm_num [PairMenu.quote] at A B
  linarith

#print axioms payFirst
end Pilot
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
