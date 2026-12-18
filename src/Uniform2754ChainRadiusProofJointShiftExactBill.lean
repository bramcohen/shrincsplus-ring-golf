import Uniform2754ChainRadiusProofJointShiftExactRows
import Uniform2754ChainRadiusProofJointShiftStreamRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 440000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)

def eventWord (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then (rootWord R i q d:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    (chargeWord D R i q e t d b:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem indexedPrice (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4)
    (p : ℕ) :
    let E := naturalDeck R i q d
    indexed D (Event.width i) q e t p (instant E (fullMax q E) ⟨7-p,by omega⟩) =
      eventWord D R i q e t d p := by
  by_cases hp : p=7
  · subst p
    simp only [indexed,eventWord,if_true]
    exact rootWordEq D R i q e t d
  simp only [indexed,eventWord,if_neg hp]
  have h : 6-p = 7-p-1 := by omega
  rw [h]
  exact chargeWordEq D R i q e t d ⟨7-p,by omega⟩

theorem replayWords (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) :
    replayPrice D R i q e t d = ∑ p ∈ range 8,eventWord D R i q e t d p := by
  let E := naturalDeck R i q d
  have h (n : ℕ) : ledgerSum E (fullMax q E) (indexed D (Event.width i) q e t) n =
      ∑ p ∈ range (n+1),eventWord D R i q e t d p := by
    induction n with
    | zero =>
      rw [ledgerSum,show (0:ℕ)+1=1 by rfl,sum_range_one]
      exact indexedPrice D R i q e t d 0
    | succ n ih =>
      rw [ledgerSum,sum_range_succ,ih]
      exact congrArg (fun v : ℚ => (∑ p ∈ range (n+1), eventWord D R i q e t d p) + v)
        (indexedPrice D R i q e t d (n+1))
  unfold replayPrice
  exact h 7
#print axioms replayWords
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
