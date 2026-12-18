import Uniform2754ChainRadiusProofJointShiftLightReady3
import Uniform2754ChainRadiusProofJointShiftLightSmallUse3to5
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

def actualCharge (q : ℕ) : Charge := fun i d => fast 5 gridUnit i q d

structure SmallOK (q : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) : Prop where
  low : 3 ≤ q
  high : q ≤ 5
  seed : ∀ d h w, tagged q w → actualCharge q i d h false w ≤ W 0 h w.k
  now : ∀ d s, s ∈ allMarked q →
    actualCharge q i d false true (Paired.Duty.start s) ≤ P s
  step : ∀ m < 6, CountChecked (Event.width i) (6-m) q (W m) (W (m+1))

namespace SmallOK
variable {q : ℕ} {i : Fin 3} {W : Counter} {P : Marked → ℕ}

theorem table (ok : SmallOK q i W P) (d : Fin 4) :
    TableOK 5 (Event.width i) q (fun a _ w => actualCharge q i d a false w) (convert W) := by
  refine ⟨ok.seed d, ?_⟩
  intro m hm a w hw
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  unfold tableStep convert
  rw [show 7-(m+1)=6-m by omega]
  exact countCheckedLe _ _ _ _ _ _ _ hu (by omega) ok.low ok.high hw (ok.step m hm)

theorem root (ok : SmallOK q i W P) (d : Fin 4) (l : ℕ) (hl : l<q+1) :
    pricedRoot (actualCharge q) i q d l ≤ countRoot (Event.width i) q l W := by
  refine (viaRootLe (ok.table d) l hl).trans ?_
  unfold viaRoot countRoot
  dsimp only
  rw [sumTo_eq]
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
  have hw : valid (Paired.Duty.start (origin l)) q := by
    simp [valid,Paired.Duty.start,origin]
    omega
  exact sum_le_sum fun n _ => lineCostLe _ _ _ _ _ _ _ _ _ (by decide) ok.high
    (small _ _ _ _ (le_trans ok.high (by decide)) hu hw)

theorem stage (ok : SmallOK q i W P) (d : Fin 4) (b : Fin 11) (hb : b.val ≤ 7)
    (V : Marked → ℕ) :
    pricedStage (actualCharge q) i q d b V ≤ countStage (Event.width i) q b V W := by
  refine (viaTableLe (ok.table d) b V).trans ?_
  unfold viaTable countStage
  dsimp only
  simp only [sumTo_eq]
  exact sum_le_sum fun y hy => sum_le_sum fun n _ =>
    lineCostLe _ _ _ _ _ _ _ _ _ hb ok.high (incomingSmall _ _ _ _ _ (le_trans ok.high (by decide)) hy)

def price (q : ℕ) (i : Fin 3) (W : Counter) (P : Marked → ℕ) (p : ℕ) :=
  let u := Event.width i
  if p=7 then
    let z := sumTo (fun l => Nat.choose q l * ((u-1)^(q-l) * countRoot u q l W)) (q+1)
    (z:ℚ)/(((u^q * deckUnit gridUnit i q 0):ℕ):ℚ)
  else if p=0 then
    let z := ∑ s ∈ allMarked q, prescribed grid u q 1 1 6 s * P s
    (z:ℚ)/((2^192 * deckUnit gridUnit i q 7:ℕ):ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed grid u q 1 1 (b.val-1)
    let z := countStage u q b (encodeYoung q v) W
    (z:ℚ)/((2^192 * deckUnit gridUnit i q b:ℕ):ℚ)

theorem ticketLe (ok : SmallOK q i W P) (d : Fin 4) (p : ℕ) :
    finalTicket grid gridUnit i q 1 1 d p ≤ price q i W P p := by
  have h : Billed (actualCharge q) q := fun _ _ _ _ _ => le_rfl
  refine (pricedTicketLe h _ _ _ _ _ _).trans ?_
  unfold pricedTicket price
  dsimp only
  split
  · rw [sumTo_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    refine sum_le_sum fun l hl => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    exact ok.root d l (mem_range.mp hl)
  split
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (ok.now d s hs)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ok.stage d _ (by dsimp;omega) _))
    (Nat.cast_nonneg _)

#print axioms ticketLe
end SmallOK
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

