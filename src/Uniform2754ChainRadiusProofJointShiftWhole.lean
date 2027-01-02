import Uniform2754ChainRadiusProofJointShiftRepeat
import Uniform2754ChainRadiusProofJointShiftWideMenu
import Uniform2754ChainRadiusProofJointShiftReplayTotal
import Uniform2754ChainRadiusProofJointShiftFast
import Uniform2754ChainRadiusProofJointShiftMass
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
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)

def chargeWord (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (b : Fin 11) :=
  ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t (b.val-1) s * deckFee R i q d b s

theorem chargeWordEq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (b : Fin 11) :
    let E := naturalDeck R i q d
    replayAt D (Event.width i) q e t (b.val-1) (instant E (fullMax q E) b) =
      (chargeWord D R i q e t d b:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ) := by
  intro E
  rw [combinedRow]
  simp only [chargeWord,Nat.cast_sum,Nat.cast_mul,sum_div,E,naturalDeck]
  exact sum_congr rfl fun s _ => div_mul_div_comm _ _ _ _

def rootWord (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) :=
  ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * deckFee R i q d 0 (origin l))

theorem rootWordEq (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) :
    let E := naturalDeck R i q d
    Fast.table (quoteTable D) (Event.width i) q (2^192)
      (Inverse.choose (slim D (Event.width i) q e t)) 7 (instant E (fullMax q E) 0) =
      (rootWord R i q d:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ) := by
  intro E
  let u := Event.width i
  let K := Inverse.choose (slim D u q e t)
  let J := Machine.gate q (Limit.limit K)
  change Forward.seed u q J (instant E (fullMax q E) 0) = _
  unfold Forward.seed rootMix rootWord
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,sum_div]
  refine sum_congr rfl fun l hl => ?_
  have good : Sound (origin l) q := rootValid (Nat.lt_succ_iff.mp (mem_range.mp hl))
  have h : J 7 (origin l) = true := by simp [J,Machine.gate,good,Limit.limit,K,Inverse.choose]
  have c : (if l=0 then 0 else instant E (fullMax q E) 0 (chooseRow J 7 (origin l))) =
      E 0 (origin l) := by
    split
    · next hl0 => subst l; exact (noStart ..).symm
    simp only [chooseRow,h,if_true,instant]
  change (q.choose l:ℚ)*(((u-1:ℕ):ℚ)^(q-l)*(if l=0 then 0 else
    instant E (fullMax q E) 0 (chooseRow J 7 (origin l))))/(u:ℚ)^q = _
  rw [c]
  unfold E naturalDeck u
  ring
#print axioms rootWordEq
end Reuse
end

section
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
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


def stageCost (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    eventWord D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem byStage (D : Books) (H : Thresholds) (t : Fin 28) :
    loadReplay D H t = ∑ p ∈ range 8,stageCost D H t p := by
  unfold stageCost loadReplay
  split
  · next h => simp [h]
  · next h =>
    simp only [if_neg h,replayWords,mul_sum,←sum_mul]
    rw [sum_comm (s:=range 8)]
    apply congrArg (· * (10^6:ℚ))
    exact sum_congr rfl fun i _ => sum_comm

theorem totalStage (now : Current) {D : Books} (ok : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) (cost : Fin 28 → ℕ → ℚ)
    (verified : ∀ t,∀ p < 8, stageCost D H t p ≤ cost t p) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y +
      (∑ t, ∑ p ∈ range 8,cost t p) + 123/1000 := by
  refine (warmTotal now ok good).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  refine sum_le_sum fun t _ => (loadUpper D ok H t (all t)).trans ?_
  rw [byStage]
  exact sum_le_sum fun p hp => verified t p (mem_range.mp hp)
#print axioms totalStage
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
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric





def hybridDeck (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (s : Marked) :=
  if b.val=7 then WideFinal.invoice C R i q d false true (Paired.Duty.start s) else
    hybridPass C (Event.width i) b.val q (Paired.Duty.start s) false false
      (hybridRoll C (Event.width i) q (fun h _ w => WideFinal.invoice C R i q d h false w)
        (7-(b.val+1)))

theorem hybridDeckBound (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (s : Marked) :
    deckFee R i q d b s ≤ hybridDeck C R i q d b s := by
  unfold deckFee hybridDeck
  split
  · exact WideFinal.rowBound C R i q d false true _
  exact hybridEarlyBound C _ _ _ _ _ (fun h w => WideFinal.rowBound C R i q d h false w) _

def hybridEvent (C : ℕ) (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4) (p : ℕ) :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l *
      ((Event.width i-1)^(q-l) * hybridDeck C R i q d 0 (origin l))
    (z:ℚ)/(((Event.width i)^q * deckUnit R i q 0:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let z := ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t (b.val-1) s *
      hybridDeck C R i q d b s
    (z:ℚ)/((2^192 * deckUnit R i q b:ℕ):ℚ)

theorem hybridEventBound (C : ℕ) (D : Books) (R : ℕ) (i : Fin 3) (q e t : ℕ) (d : Fin 4)
    (p : ℕ) : eventWord D R i q e t d p ≤ hybridEvent C D R i q e t d p := by
  unfold eventWord hybridEvent
  split
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact sum_le_sum fun l _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (hybridDeckBound C R i q d _ _))
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  exact sum_le_sum fun s _ => Nat.mul_le_mul_left _ (hybridDeckBound C R i q d _ _)

def hybridStage (C : ℕ) (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :=
  if t.val+1 ≤ 2 then (0:ℚ) else
  (∑ i : Fin 3, Load.commonPrice i t * (∑ d, Load.unitCap i *
    hybridEvent C D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p)) * 10^6

theorem hybridStageBound (C : ℕ) (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) :
    stageCost D H t p ≤ hybridStage C D H t p := by
  unfold stageCost hybridStage
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (hybridEventBound C D _ i _ _ _ d p) (Load.capPos i)

theorem hybridTotal (C : ℕ) (now : Current) {D : Books} (ok : Correct D)
    {P : GridInvoice.WidthPolicy} {Y : GridInvoice.Values} (good : GridInvoice.Accepted D P Y)
    (H : Thresholds) (all : ∀ t, Check D H t) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge D P Y +
      (∑ t, ∑ p ∈ range 8,hybridStage C D H t p) + 123/1000 :=
  totalStage now ok good H all _ (fun t p _ => hybridStageBound C D H t p)
#print axioms hybridTotal
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
