import Uniform2754ChainRadiusProofJointShiftLightSixTransfer
import Uniform2754ChainRadiusProofJointShiftLightTable
import Uniform2754ChainRadiusProofJointShiftLightInvoice
import Uniform2754ChainRadiusProofJointShiftLightSumStage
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


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)

open WideFinal
set_option autoImplicit false

/-- The terminal price of a load read off a table of tagged-window continuations
`T : Table` (one value per tagged window, not one per follower count), in the shape of
`Six.price`; `viaRoot` and `viaTable` replace `countRoot` and `countStage`. -/
def walkPrice (q e t : ℕ) (i : Fin 3) (T : Table) (P : Marked → ℕ) (p : ℕ) : ℚ :=
  if p=7 then
    let z := ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * viaRoot T i q l)
    (z:ℚ)/(((Event.width i)^q * deckUnit gridUnit i q 0:ℕ):ℚ)
  else if p=0 then
    let z := ∑ s ∈ allMarked q, prescribed grid (Event.width i) q e t 6 s * P s
    (z:ℚ)/((2^192 * deckUnit gridUnit i q 7:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed grid (Event.width i) q e t (b.val-1)
    let z := viaTable T i q b (encodeYoung q v)
    (z:ℚ)/((2^192 * deckUnit gridUnit i q b:ℕ):ℚ)

def walkScaled (t : Fin 28) (e a : ℕ) (i : Fin 3) (T : Table) (P : Marked → ℕ) (p : ℕ) : ℚ :=
  Load.commonPrice i t * (Load.unitCap i * walkPrice (t.val+1) e a i T P p) * 10^6

/-- Hypotheses of a load priced by table rolling: the base inequality `first` bounds the
merged end charge on every tagged window by the level-0 table, `step` is one `tableStep`
per level, and `now` bounds the charge of the initial states by `P`. No panel `Z`, no
`ReadyEnd`, no `SmallLane.Prices`, and no bound `q ≤ 6`. -/
structure WalkOK (q : ℕ) (i : Fin 3) (T : Table) (P : Marked → ℕ) : Prop where
  low : 3 ≤ q
  first : ∀ a w, tagged q w → merged (actualCharge q) i 0 a false w ≤ T 0 a true w
  now : ∀ s, s ∈ allMarked q →
    merged (actualCharge q) i 0 false true (Paired.Duty.start s) ≤ P s
  step : ∀ m < 6, ∀ a w, tagged q w →
    tableStep 5 (Event.width i) q T m a w ≤ T (m+1) a true w

namespace WalkOK
variable {q : ℕ} {i : Fin 3} {T : Table} {P : Marked → ℕ}

theorem table (ok : WalkOK q i T P) :
    TableOK 5 (Event.width i) q (fun a _ w => merged (actualCharge q) i 0 a false w) T :=
  ⟨ok.first, ok.step⟩

theorem ticketLe (ok : WalkOK q i T P) (e a p : ℕ) :
    (∑ d, finalTicket grid gridUnit i q e a d p) ≤ walkPrice q e a i T P p := by
  have h : Billed (actualCharge q) q := fun _ _ _ _ _ => le_rfl
  refine (sum_le_sum fun d _ => pricedTicketLe h grid i e a d p).trans ?_
  rw [←mergedTicket]
  unfold pricedTicket walkPrice
  dsimp only
  split
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    refine sum_le_sum fun l hl => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    exact viaRootLe ok.table l (mem_range.mp hl)
  split
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (ok.now s hs)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (viaTableLe ok.table _ _))
    (Nat.cast_nonneg _)

#print axioms ticketLe
end WalkOK

/-- Every load-six counter table gives a window table: the existing result is a corollary. -/
theorem Six.TaggedOK.toWalk {q : ℕ} {i : Fin 3} {W : Counter} {P : Marked → ℕ}
    (ok : Six.TaggedOK q i W P) : WalkOK q i (convert W) P :=
  ⟨ok.low, (ok.table 0).first, fun s hs => ok.now 0 s hs, (ok.table 0).later⟩

structure WalkBound (t : Fin 28) (H : Thresholds) (i : Fin 3) (T : Table) (P : Marked → ℕ)
    (v : Fin 8 → ℕ) : Prop where
  valid : WalkOK (t.val+1) i T P
  bound : ∀ p : Fin 8, walkScaled t (H i t).1 (H i t).2 i T P p.val ≤ (v p:ℚ)/10^9

theorem walkBill (t : Fin 28) (H : Thresholds)
    (T : Fin 3 → Table) (P : Fin 3 → Marked → ℕ) (v : Fin 3 → Fin 8 → ℕ)
    (ok : ∀ i, WalkBound t H i (T i) (P i) (v i)) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p:ℚ)/10^9) := by
  have ht := (ok 0).valid.low
  conv_rhs => rw [sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun p _ => ?_
  unfold subtotal
  rw [if_neg (by omega),sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum]
  have bv := (ok i).bound p
  have step := (ok i).valid.ticketLe (H i t).1 (H i t).2 p.val
  refine le_trans (b:=Load.commonPrice i t * (Load.unitCap i *
    walkPrice (t.val+1) (H i t).1 (H i t).2 i (T i) (P i) p.val) * 10^6) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
    exact mul_le_mul_of_nonneg_left step (Load.capPos i)
  exact bv

#print axioms walkBill
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
