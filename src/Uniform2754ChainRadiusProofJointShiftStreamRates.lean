import Uniform2754ChainRadiusProofJointShiftFast
import Uniform2754ChainRadiusProofJointShiftMass
import Uniform2754ChainRadiusProofJointShiftStream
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
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
def indexed (D : Books) (u q e t : ℕ) (p : ℕ) :=
  if p=7 then Fast.table (quoteTable D) u q (2^192) (Inverse.choose (slim D u q e t)) 7
  else replayAt D u q e t (6-p)

theorem indexedUpper (D : Books) (u q e t : ℕ) (hu : Width u) (hq : q ≤ 28)
    (ok : (List.range 6).all (binding D u q e t).test = true) (p : ℕ) :
    Below q (Fast.table (quoteTable D) u q (2^192) (Inverse.choose (slim D u q e t)) p)
      (indexed D u q e t p) := by
  by_cases h : p=7
  · subst p
    simp only [indexed,if_true]
    exact fun _ _ => le_rfl
  simp only [indexed,Fast.table,if_neg h]
  exact replayUpper _ _ _ _ _ hu hq ok _ (by omega)

theorem ledgerUpper (D : Books) (u q e t : ℕ) (hu : Width u) (hq : q ≤ 28)
    (ok : (List.range 6).all (binding D u q e t).test = true) (p : ℕ)
    (E : Evt) (G : MaxEvt) (ep : ∀ b s,0 ≤ E b s) (gp : ∀ b l,0 ≤ G b l) :
    ledgerSum E G (Fast.table (quoteTable D) u q (2^192) (Inverse.choose (slim D u q e t))) p ≤
      ledgerSum E G (indexed D u q e t) p := by
  have pos (b : Fin 11) (r : Row) (_ : Forward.Safe q r) : 0 ≤ instant E G b r := by
    cases r
    · exact ep _ _
    exact gp _ _
  induction p with
  | zero => exact indexedUpper _ _ _ _ _ hu hq ok 0 _ (pos 7)
  | succ p ih =>
    rw [ledgerSum,ledgerSum]
    exact add_le_add ih (indexedUpper _ _ _ _ _ hu hq ok _ _ (pos _))

def replayPrice (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) :=
  let E := naturalDeck R i q d
  ledgerSum E (fullMax q E) (indexed D (Event.width i) q e t) 7

theorem paidReplay (D : Books) (hD : Correct D) (R : ℕ) (i : Fin 3) (q e t : ℕ)
    (d : Fin 4) (hq : q ≤ 28)
    (ok : (List.range 6).all (binding D (Event.width i) q e t).test = true) :
    collect (Event.width i) q (lanes shelf (2^500) (Event.width i))
      (naturalDeck R i q d) 7 (beginWalk (Event.width i) q) ≤ replayPrice D R i q e t d := by
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  have ep (b : Fin 11) (s : Marked) : 0 ≤ naturalDeck R i q d b s :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (reuseBound R i q d hq _ (fullPos _ _ ep) (fullLe _ _ ep) _ (usable D hD)
    (Inverse.choose (slim D (Event.width i) q e t))).trans
    (ledgerUpper _ _ _ _ _ hu hq ok 7 _ _ ep
      (fullPos _ _ ep))
#print axioms paidReplay
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
