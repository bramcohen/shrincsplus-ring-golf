import Uniform2754ChainRadiusProofBatch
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

def startG (i : Fin 3) : Status := if i=0 then .centered else .pending
def choiceR (i : Fin 3) : Choice := if i=0 then .plain (.initial 4) else .plain .dark
def afterT := afterwards 7 startG defer choiceR
def baseStats := stats 0 startG choiceR afterT (univ \ Cohorts.live afterT)
def actual (j : ℕ) := adjust (radiusAt choiceR) (dataCell 0 choiceR baseStats j)

theorem noExtras (c : Context) (l : ℕ) (b : Fin 4 → ℕ) :
    PackedRow.run c 3 l 0 b 0 {0} ∅ (program 3 0) =
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) := by
  unfold PackedRow.run PackedRow.oneMask
  simp [earlySlots,Witness.suffix,stackList,PackedRow.fine,
    History2754.firstLoss]

theorem menuBound (j : ℕ) (small : j ≤ 1) :
    menuPrice 0 {0} startG choiceR ∅ 0 j * 2^180 ≤ (PairMenu.quote j : ℚ) := by
  have eq : menuPrice 0 {0} startG choiceR ∅ 0 j =
      max 0 ((actual j).bill 3 0 {0} ∅ (program 3 0)) := by
    simp only [menuPrice,actual,baseStats,afterT,Prod.snd_zero,tsub_zero]
  have wh : (actual j).withheldCount = 0 := by
    change (∑ x,withheld 0 (choiceR x)) = 0
    refine sum_eq_zero fun i _ => ?_
    fin_cases i <;> rfl
  rw [eq,Cell.bill,wh,noExtras]
  suffices ∀ z : Fin 2, max 0 (PackedRow.run (actual z.val).ctx 3 1 0 (fun _ => 0) 0 {0} ∅
      (program 3 0)) * 2^180 ≤ (PairMenu.quote z.val : ℚ) from this ⟨j,by omega⟩
  intro z
  have h := PairMenu.pricePair (actual z.val).ctx (by fin_cases z <;> decide +kernel) (by rfl)
    (by fin_cases z <;> decide +kernel) (by rfl) (by fin_cases z <;> decide +kernel)
    (show z.val ≤ 1 by omega) 1 (by fin_cases z <;> decide +kernel)
  rw [one_mul,show (actual z.val).ctx.active = z.val by rfl] at h
  exact h

theorem dom : Paired.History2754Arrival.domain 7 startG := by
  intro i
  unfold startG
  split <;> trivial

theorem live_eq : (Cohorts.live afterT).card = 1 := by decide +kernel

theorem emptyReached (freq : Code → ℕ) (cs : List Code) : Reached freq cs 0 := by
  induction cs with
  | nil => exact .zero
  | cons c cs ih =>
    have h := Reached.add (c:=c) (k:=0) (mem_range.mpr (by omega)) ih
    simpa using h

#print axioms menuBound
end Pilot
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
