import Uniform2754ChainRadiusProofJointShiftLightFeeBase
import Uniform2754ChainRadiusProofJointShiftLightMenuMask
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
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
set_option autoImplicit false

/-- `(d, m, r)` occurs in `contracted`: `m` is selected for `d` at some incoming and first
flags and `r` is the cardinality of its due set. -/
def Reach (d : Fin 4) (m : Mask) (r : ℕ) : Prop :=
  ∃ inc fst : Bool, m ∈ Paired.Duty.selected d inc fst ∧ r = (Partial.due inc d m).card

/-- `FeeKept` with the row condition `w.k + w.x + E + L ≤ n` under which `rowWeight` is nonzero. -/
def FeeKeptRow (R n C : ℕ) (i : Fin 3) (F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ) : Prop :=
  ∀ (d : Fin 4) (inc fst : Bool) (w : Window) (E L s : ℕ) (m : Mask),
    w.k+w.x+E+L ≤ n →
    s ∈ range (populationSize w.k (fun t : Bool => if t then L else E)+1) →
    m ∈ Paired.Duty.selected d inc fst →
    weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
      (n-(advance w E L).k) (E+L) s (Partial.due inc d m) m ≠ 0 →
    cached R n d (advance w E L) s m (Partial.due inc d m).card
      ≤ F d (advance w E L) s m (Partial.due inc d m).card

theorem contracted_le_contractedF_row {R n C : ℕ} {i : Fin 3}
    {F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ}
    (hF : FeeKeptRow R n C i F) (d : Fin 4) (inc fst : Bool) (w : Window) (E L : ℕ)
    (hk : w.k+w.x+E+L ≤ n) :
    contracted C R i n d inc fst w E L ≤ contractedF C i n d inc fst w E L (F d) := by
  unfold contracted contractedF
  dsimp only
  exact sum_le_sum fun s hs => sum_le_sum fun m hm =>
    gateLe fun hne => hF d inc fst w E L s m hk hs hm hne

/-- A nonzero `weight` forces `s + b + l.card ≤ n`. -/
theorem weight_ne_zero_le {C u k : ℕ} {L : Bool → ℕ} {n b c s : ℕ} {l m : Mask}
    (h : weight C u k L n b c s l m ≠ 0) : s + b + l.card ≤ n := by
  by_contra hn
  apply h
  unfold weight
  split
  · unfold eligibleWeight
    simp [hn]
  · simp [hn]

/-- The fee table of a load: the mask-keyed menu price at the group price `G d m r k`. -/
def menuF (q : ℕ) (G : Fin 4 → Mask → ℕ → ℕ → MaskPrice) :
    Fin 4 → Window → ℕ → Mask → ℕ → ℕ :=
  fun d z s m r => menuPriceV q r (q-z.k) s z.x (G d m r z.k)

/-- Complete list of what the paper side owes for a load `q ≤ 7`: `hbound` (the group-price
bound `MenuBoundV` for every reached `(d, m, r)` and every follower count `k ≥ r`) and
`hfront` (`emptyFront`), nothing else. -/
theorem feeKeptRow_of_menu {q : ℕ} (i : Fin 3) (hq : q ≤ 7)
    (G : Fin 4 → Mask → ℕ → ℕ → MaskPrice)
    (hbound : ∀ (d : Fin 4) (m : Mask) (r k : ℕ), Reach d m r → r ≤ k → k ≤ q →
      MenuBoundV q r (q-k) d m (G d m r k))
    (hfront : ∀ (d : Fin 4) (m : Mask) (r k : ℕ), Reach d m r → r ≤ k → k ≤ q →
      emptyFront r q d (q-k) m 1) :
    FeeKeptRow gridUnit q 5 i (menuF q G) := by
  intro d inc fst w E L s m hk hs hm hw
  have hle := weight_ne_zero_le hw
  have hz : (advance w E L).k = w.k+E+L := rfl
  have hk' : (advance w E L).k ≤ q := by omega
  have ok : s + (Partial.due inc d m).card ≤ (advance w E L).k := by omega
  have hr : (Partial.due inc d m).card ≤ (advance w E L).k := by omega
  have hreach : Reach d m (Partial.due inc d m).card := ⟨inc, fst, hm, rfl⟩
  exact menuPriceBoundV (advance w E L)
    (hbound d m _ _ hreach hr hk') (hfront d m _ _ hreach hr hk') s ok hk' hq

#print axioms feeKeptRow_of_menu
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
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

theorem fast_le_fastF_row {q : ℕ} {i : Fin 3} {F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ}
    (hF : WideFinal.FeeKeptRow gridUnit q 5 i F) (d : Fin 4) (h j : Bool) (w : Window) :
    fast 5 gridUnit i q d h j w ≤ fastF q i d (F d) h j w := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : w.k+w.x+x%(q+1)+x/(q+1) ≤ q
  · exact Nat.mul_le_mul_left _ (WideFinal.contracted_le_contractedF_row hF d h j w _ _ hx)
  · have z : rowWeight q (Event.width i) w x = 0 := if_neg hx
    rw [z, zero_mul, zero_mul]

theorem merged_le_baseTable_row {q : ℕ} {i : Fin 3}
    {F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ}
    (hF : WideFinal.FeeKeptRow gridUnit q 5 i F) (a : Bool) (w : Window) :
    merged (actualCharge q) i 0 a false w ≤ baseTable q i F a true w :=
  sum_le_sum fun d _ => fast_le_fastF_row hF d a false w

/-- `WalkOK` for a load `q ≤ 7` from the menu hypotheses `hbound` and `hfront` alone, the
level-0 table `h0`, and `now`/`step`. -/
theorem WalkOK.ofMenu {q : ℕ} {i : Fin 3} {T : Table} {P : Marked → ℕ}
    (low : 3 ≤ q) (hq : q ≤ 7) (G : Fin 4 → Mask → ℕ → ℕ → WideFinal.MaskPrice)
    (hbound : ∀ (d : Fin 4) (m : Mask) (r k : ℕ), WideFinal.Reach d m r → r ≤ k → k ≤ q →
      WideFinal.MenuBoundV q r (q-k) d m (G d m r k))
    (hfront : ∀ (d : Fin 4) (m : Mask) (r k : ℕ), WideFinal.Reach d m r → r ≤ k → k ≤ q →
      WideFinal.emptyFront r q d (q-k) m 1)
    (h0 : ∀ a w, tagged q w → baseTable q i (WideFinal.menuF q G) a true w ≤ T 0 a true w)
    (now : ∀ s, s ∈ allMarked q →
      merged (actualCharge q) i 0 false true (Paired.Duty.start s) ≤ P s)
    (step : ∀ m < 6, ∀ a w, tagged q w →
      tableStep 5 (Event.width i) q T m a w ≤ T (m+1) a true w) :
    WalkOK q i T P :=
  ⟨low, fun a w hw => (merged_le_baseTable_row
      (WideFinal.feeKeptRow_of_menu i hq G hbound hfront) a w).trans (h0 a w hw), now, step⟩

#print axioms WalkOK.ofMenu
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
