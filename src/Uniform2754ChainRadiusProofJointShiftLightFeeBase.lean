import Uniform2754ChainRadiusProofJointShiftLightContract
import Uniform2754ChainRadiusProofJointShiftLightTotal
import Uniform2754ChainRadiusProofJointShiftLightWalkBase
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


open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
set_option autoImplicit false

/-- The contraction of `contracted` with the fee `cached R n d z s m r` replaced by a
table `F z s m r`; the index set and the weights are exactly those of `contracted`. -/
def contractedF (C : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) (F : Window → ℕ → Mask → ℕ → ℕ) :=
  let H := fun t : Bool => if t then L else E
  let z := advance w E L
  ∑ s ∈ range (populationSize w.k H+1),
    ∑ m ∈ Paired.Duty.selected d inc fst,
      let l := Partial.due inc d m
      weight C (Event.width i) w.k H n (n-z.k) (E+L) s l m * F z s m l.card

/-- `F d` bounds `cached` at every `(s, m)` that `contracted` keeps with a nonzero weight. -/
def FeeKept (R n C : ℕ) (i : Fin 3) (F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ) : Prop :=
  ∀ (d : Fin 4) (inc fst : Bool) (w : Window) (E L s : ℕ) (m : Mask),
    s ∈ range (populationSize w.k (fun t : Bool => if t then L else E)+1) →
    m ∈ Paired.Duty.selected d inc fst →
    weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
      (n-(advance w E L).k) (E+L) s (Partial.due inc d m) m ≠ 0 →
    cached R n d (advance w E L) s m (Partial.due inc d m).card
      ≤ F d (advance w E L) s m (Partial.due inc d m).card

theorem gateLe {a b c : ℕ} (h : a ≠ 0 → b ≤ c) : a * b ≤ a * c := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact Nat.mul_le_mul_left _ (h ha.ne')

theorem contracted_le_contractedF {R n C : ℕ} {i : Fin 3} {F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ}
    (hF : FeeKept R n C i F) (d : Fin 4) (inc fst : Bool) (w : Window) (E L : ℕ) :
    contracted C R i n d inc fst w E L ≤ contractedF C i n d inc fst w E L (F d) := by
  unfold contracted contractedF
  dsimp only
  exact sum_le_sum fun s hs => sum_le_sum fun m hm =>
    gateLe fun hne => hF d inc fst w E L s m hs hm hne

#print axioms contracted_le_contractedF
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

/-- The end charge of `fast` with `cached` replaced by the fee table `F`. -/
def fastF (q : ℕ) (i : Fin 3) (d : Fin 4) (F : Window → ℕ → Mask → ℕ → ℕ) : EndPrice :=
  fun h j w => ∑ x ∈ range ((q+1)^2),
    rowWeight q (Event.width i) w x *
      WideFinal.contractedF 5 i q d h j w (x%(q+1)) (x/(q+1)) F

/-- The base table of a load from a fee table: the sum over the four positions. -/
def baseTable (q : ℕ) (i : Fin 3) (F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ) :
    Bool → Bool → Window → ℕ :=
  fun a _ w => ∑ d, fastF q i d (F d) a false w

theorem fast_le_fastF {q : ℕ} {i : Fin 3} {F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ}
    (hF : WideFinal.FeeKept gridUnit q 5 i F) (d : Fin 4) (h j : Bool) (w : Window) :
    fast 5 gridUnit i q d h j w ≤ fastF q i d (F d) h j w :=
  sum_le_sum fun x _ => Nat.mul_le_mul_left _
    (WideFinal.contracted_le_contractedF hF d h j w _ _)

theorem merged_le_baseTable {q : ℕ} {i : Fin 3} {F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ}
    (hF : WideFinal.FeeKept gridUnit q 5 i F) (a : Bool) (w : Window) :
    merged (actualCharge q) i 0 a false w ≤ baseTable q i F a true w :=
  sum_le_sum fun d _ => fast_le_fastF hF d a false w

/-- `WalkOK` from a fee table: the only load-specific input left is `FeeKept`, the bound on
`cached` at the kept `(s, m)`, and the level-0 table dominating `baseTable`. -/
theorem WalkOK.ofFees {q : ℕ} {i : Fin 3} {T : Table} {P : Marked → ℕ}
    {F : Fin 4 → Window → ℕ → Mask → ℕ → ℕ}
    (low : 3 ≤ q) (hF : WideFinal.FeeKept gridUnit q 5 i F)
    (h0 : ∀ a w, tagged q w → baseTable q i F a true w ≤ T 0 a true w)
    (now : ∀ s, s ∈ allMarked q →
      merged (actualCharge q) i 0 false true (Paired.Duty.start s) ≤ P s)
    (step : ∀ m < 6, ∀ a w, tagged q w →
      tableStep 5 (Event.width i) q T m a w ≤ T (m+1) a true w) :
    WalkOK q i T P :=
  ⟨low, fun a w hw => (merged_le_baseTable hF a w).trans (h0 a w hw), now, step⟩

#print axioms WalkOK.ofFees
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
