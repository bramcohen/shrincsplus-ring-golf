import Uniform2754ChainRadiusProofJointShiftLightTotal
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
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later

abbrev Charge := Fin 3 → Fin 4 → EndPrice
def Billed (cap : Charge) (q : ℕ) :=
  ∀ i d h j w, fast 5 gridUnit i q d h j w ≤ cap i d h j w

def pricedRoot (cap : Charge) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ) :=
  walk 5 (Event.width i) q (fun h _ w => cap i d h false w) 7
    false false (Paired.Duty.start (origin l))


theorem pricedRootLe {cap : Charge} {q : ℕ} (ok : Billed cap q) (i : Fin 3) (d : Fin 4) (l : ℕ) :
    finalRoot gridUnit i q d l ≤ pricedRoot cap i q d l := by
  unfold finalRoot pricedRoot
  conv_lhs => rw [walk]
  conv_rhs => rw [walk]
  exact sum_le_sum fun _ _ => nextBound _ _ _ _ _ _ _ _ _ _ _
    (walkBound _ _ _ _ _ (fun h w => ok i d h false w) 6)

def pricedStage (cap : Charge) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := walk 5 u q (fun k _ w => cap i d k false w) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost 5 u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) G n


theorem pricedStageLe {cap : Charge} {q : ℕ} (ok : Billed cap q) (i : Fin 3)
    (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :
    finalStage gridUnit i q d b V ≤ pricedStage cap i q d b V := by
  unfold finalStage pricedStage
  dsimp only
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => nextBound _ _ _ _ _ _ _ _ _ _ _
    (walkBound _ _ _ _ _ (fun h w => ok i d h false w) _)

def pricedTicket (D : Books) (cap : Charge) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * pricedRoot cap i q d l)
    (z:ℚ)/(((Event.width i)^q * deckUnit gridUnit i q 0:ℕ):ℚ)
  else if p=0 then
    let z := ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t 6 s *
      cap i d false true (Paired.Duty.start s)
    (z:ℚ)/((2^192 * deckUnit gridUnit i q 7:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed D (Event.width i) q e t (b.val-1)
    let z := pricedStage cap i q d b (encodeYoung q v)
    (z:ℚ)/((2^192 * deckUnit gridUnit i q b:ℕ):ℚ)


theorem pricedTicketLe {cap : Charge} {q : ℕ} (ok : Billed cap q) (D : Books) (i : Fin 3)
    (e t : ℕ) (d : Fin 4) (p : ℕ) :
    finalTicket D gridUnit i q e t d p ≤ pricedTicket D cap i q e t d p := by
  unfold finalTicket pricedTicket
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sum_le_sum fun l _ =>
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pricedRootLe ok _ _ _)))) (Nat.cast_nonneg _)
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sum_le_sum fun s _ =>
      Nat.mul_le_mul_left _ (ok i d false true (Paired.Duty.start s)))) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (pricedStageLe ok _ _ _ _)) (Nat.cast_nonneg _)

def charged (cap : Charge) (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    pricedTicket D cap i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6


theorem chargedLe {cap : Charge} (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ)
    (ok : Billed cap (t.val+1)) :
    subtotal D H t p ≤ charged cap D H t p := by
  unfold subtotal charged
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    (by unfold Load.commonPrice Load.common; positivity)
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (pricedTicketLe ok _ _ _ _ _ _) (Load.capPos i)

#print axioms chargedLe
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
