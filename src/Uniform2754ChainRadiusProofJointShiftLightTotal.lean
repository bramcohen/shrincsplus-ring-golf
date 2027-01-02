import Uniform2754ChainRadiusProofJointShiftLightWalk
import Uniform2754ChainRadiusProofJointShiftLightContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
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



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later


def rootCost (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ) :=
  walk 5 (Event.width i) q (fun h _ w => WideFinal.invoice 5 R i q d h false w) 7
    false false (Paired.Duty.start (origin l))

theorem rootCostEq (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ)
    (hq : q ≤ 28) (hl : l ≤ q) :
    rootCost R i q d l = slicedDeck 5 R i q d 0 (origin l) := by
  have hw : valid (Paired.Duty.start (origin l)) q := by
    simpa [valid,Paired.Duty.start,origin] using hl
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide +kernel
  rw [rootCost,walkEq _ _ _ _ (by decide) hu hq _ _ _ _ hw]
  rfl

def ticket (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * rootCost R i q d l)
    (z:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ)
  else if p=0 then slicedEvent 5 D R i q e t d p else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed D (Event.width i) q e t (b.val-1)
    let z := completeStage 5 R i q d b (encodeYoung q v)
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem ticketEq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ)
    (hq : q ≤ 28) :
    ticket D R i q e t d p = flight D R i q e t d p := by
  by_cases h : p=7
  · simp only [ticket,flight,h,or_true,if_true,slicedEvent]
    congr 2
    exact sum_congr rfl fun l hl => by rw [rootCostEq _ _ _ _ l hq (by have := mem_range.mp hl;omega)]
  by_cases g : p=0
  · simp [ticket,flight,h,g]
  simp only [ticket,flight,h,g,or_self,if_false]
  rw [completeStageEq 5 R i q d ⟨7-p,by omega⟩ _ (by decide) (by dsimp;omega) hq]

def stage (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    ticket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem stageEq (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :
    stage D H t p = flightStage D H t p := by
  unfold stage flightStage
  simp only [ticketEq D gridUnit _ (t.val+1) _ _ _ p (by omega)]

theorem load (D : Books) (H : Thresholds) (t : Fin 28)
    (h : measured t ≤ ∑ p ∈ range 8, flightStage D H t p) :
    measured t ≤ ∑ p ∈ range 8, stage D H t p := by
  simpa only [stageEq] using h
#print axioms load
end Later
end Reuse
end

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



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later



abbrev EndPrice := Bool → Bool → Window → ℕ

def fast (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) : EndPrice :=
  fun h j w => ∑ x ∈ range ((q+1)^2),
    rowWeight q (Event.width i) w x * WideFinal.contracted C R i q d h j w (x%(q+1)) (x/(q+1))

theorem fastBound (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (h j : Bool) (w : Window) :
    WideFinal.invoice C R i q d h j w ≤ fast C R i q d h j w := by
  refine sum_le_sum fun x _ => Nat.mul_le_mul_left _ ?_
  rw [←WideFinal.contractedEq]
  exact WideFinal.envelopeBound _ _ _ _ _ _ _ _ _ _

theorem nextBound (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F G : Paired.Duty.Numeric.Kernel) (n : ℕ)
    (h : ∀ a x,F a true x ≤ G a true x) :
    vectorCost C u b q w i j M F n ≤ vectorCost C u b q w i j M G n := by
  unfold vectorCost
  split
  · exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (h _ _))
  · exact le_rfl

theorem walkBound (C u q : ℕ) (F G : Paired.Duty.Numeric.Kernel)
    (h : ∀ a x,F a true x ≤ G a true x) (n : ℕ) :
    ∀ a x, walk C u q F n a true x ≤ walk C u q G n a true x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro a x
    simp only [walk]
    exact sum_le_sum fun _ _ => nextBound _ _ _ _ _ _ _ _ _ _ _ ih

def finalRoot (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ) :=
  walk 5 (Event.width i) q (fun h _ w => fast 5 R i q d h false w) 7
    false false (Paired.Duty.start (origin l))

theorem rootBound (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ) :
    rootCost R i q d l ≤ finalRoot R i q d l := by
  unfold rootCost finalRoot
  conv_lhs => rw [walk]
  conv_rhs => rw [walk]
  exact sum_le_sum fun _ _ => nextBound _ _ _ _ _ _ _ _ _ _ _
    (walkBound _ _ _ _ _ (fun h w => fastBound _ _ _ _ _ h false w) 6)

def finalStage (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := walk 5 u q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost 5 u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) G n

theorem finalStageBound (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :
    completeStage 5 R i q d b V ≤ finalStage R i q d b V := by
  unfold completeStage finalStage
  dsimp only
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => nextBound _ _ _ _ _ _ _ _ _ _ _
    (walkBound _ _ _ _ _ (fun h w => fastBound _ _ _ _ _ h false w) _)

def finalTicket (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * finalRoot R i q d l)
    (z:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ)
  else if p=0 then
    let z := ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t 6 s *
      fast 5 R i q d false true (Paired.Duty.start s)
    (z:ℚ)/((2^192 * deckUnit R i q 7:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed D (Event.width i) q e t (b.val-1)
    let z := finalStage R i q d b (encodeYoung q v)
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem finalTicketBound (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :
    ticket D R i q e t d p ≤ finalTicket D R i q e t d p := by
  unfold ticket finalTicket
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sum_le_sum fun l _ =>
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rootBound _ _ _ _ _)))) (Nat.cast_nonneg _)
  split
  · next h =>
    subst p
    simp only [slicedEvent,show ¬(0:ℕ)=7 by decide,if_false]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact sum_le_sum fun s _ => Nat.mul_le_mul_left _ (fastBound 5 R i q d false true (Paired.Duty.start s))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (finalStageBound _ _ _ _ _ _)) (Nat.cast_nonneg _)

def subtotal (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem entire (D : Books) (H : Thresholds) (t : Fin 28)
    (h : measured t ≤ ∑ p ∈ range 8, flightStage D H t p) :
    measured t ≤ ∑ p ∈ range 8, subtotal D H t p := by
  refine (load D H t h).trans (sum_le_sum fun p _ => ?_)
  unfold stage subtotal
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    (by unfold Load.commonPrice Load.common; positivity)
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (finalTicketBound _ _ _ _ _ _ _ _) (Load.capPos i)
#print axioms entire
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
