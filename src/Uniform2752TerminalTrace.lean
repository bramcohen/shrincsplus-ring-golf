import Uniform2752TerminalMenu
import Uniform2754ChainRadiusProofJointShiftLightSixTransfer

/-! Every intermediate price remains valid on the computed Terminal trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def menuTrace (u q : ℕ) (F : CountFee) : Counter
  | 0 => F
  | m+1 => menuApply u (6-m) q (menuTrace u q F m)

theorem trace_le {q : ℕ} {i : Fin 3} {W : Counter} {P : Marked → ℕ}
    (ok : TaggedOK q i W P) (m : ℕ) (hm : m ≤ 6) :
    MenuLe (menuTrace (Event.width i) q (W 0) m) (W m) := by
  induction m with
  | zero => exact fun _ _ => le_rfl
  | succ m ih =>
    exact (menu_iff (Event.width i) (6-m) q _ (W (m+1))).mp
      (menu_mono_left (ih (by omega)) (ok.step m (by omega)))

theorem trace_valid {q : ℕ} {i : Fin 3} {W : Counter} {P : Marked → ℕ}
    (ok : TaggedOK q i W P) :
    TaggedOK q i (menuTrace (Event.width i) q (W 0)) P := by
  refine ⟨ok.low, ok.high, ok.seed, ok.now, ?_⟩
  intro m _
  exact (menu_iff _ _ _ _ _).mpr (fun _ _ => le_rfl)

theorem trace_line (u b q : ℕ) (w : Paired.Window) (i j : Bool) (M : ℕ → ℕ)
    {F G : CountFee} (fg : MenuLe F G) (n : ℕ) :
    lineCost u b q w i j M F n ≤ lineCost u b q w i j M G n := by
  unfold lineCost dot
  simp only [sumTo_eq]
  split_ifs
  · gcongr <;> exact fg _ _
  · exact le_rfl

theorem trace_root {X W : Counter} (le : ∀ m ≤ 6, MenuLe (X m) (W m))
    (u q l : ℕ) : countRoot u q l X ≤ countRoot u q l W := by
  simp only [countRoot, sumTo_eq]
  exact sum_le_sum fun n _ => trace_line _ _ _ _ _ _ _ (le 6 le_rfl) n

theorem trace_stage {X W : Counter} (le : ∀ m ≤ 6, MenuLe (X m) (W m))
    (u q : ℕ) (b : Fin 11) (V : Marked → ℕ) :
    countStage u q b V X ≤ countStage u q b V W := by
  simp only [countStage, sumTo_eq]
  exact sum_le_sum fun _ _ => sum_le_sum fun n _ =>
    trace_line _ _ _ _ _ _ _ (le (7-(b.val+1)) (by omega)) n

theorem trace_price {X W : Counter} (le : ∀ m ≤ 6, MenuLe (X m) (W m))
    (q e t : ℕ) (i : Fin 3) (P : Marked → ℕ) (p : ℕ) :
    price q e t i X P p ≤ price q e t i W P p := by
  simp only [price, sumTo_eq]
  split_ifs
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    exact sum_le_sum fun l _ =>
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (trace_root le _ _ l))
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (trace_stage le _ _ _ _))
      (Nat.cast_nonneg _)

theorem trace_width {t : Fin 28} {H : Thresholds} {i : Fin 3}
    {W : Counter} {P : Marked → ℕ} {v : Fin 8 → ℕ}
    (ok : TaggedOK.WidthBound t H i W P v) :
    TaggedOK.WidthBound t H i
      (menuTrace (Event.width i) (t.val+1) (W 0)) P v := by
  refine ⟨trace_valid ok.valid, ?_⟩
  intro p
  refine le_trans ?_ (ok.bound p)
  have cp : 0 ≤ Load.commonPrice i t := by
    unfold Load.commonPrice Load.common
    positivity
  unfold scaled
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (trace_price (trace_le ok.valid) _ _ _ i P p.val)
      (Load.capPos i)) cp) (by positivity)

#print axioms trace_le
#print axioms trace_valid
#print axioms trace_line
#print axioms trace_root
#print axioms trace_stage
#print axioms trace_price
#print axioms trace_width

end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
