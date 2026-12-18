import Alias29CandidatePlan
import Alias29SelectCoef
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {u b : ℕ} (o : Overlay b g)
theorem commonRate (hu : Width u) (hb : b < 11) :
    startRate u b ≤ startRate (Integer.firstWidth u b) b := by
  rcases hu with rfl|rfl|rfl <;> interval_cases b <;> decide +kernel
theorem sameStart (u b : ℕ) : starts (Integer.firstWidth u b) b = starts u b := by
  unfold Integer.firstWidth starts
  split_ifs <;> first | rfl | omega
theorem firstValid (hu : Width u) (b : ℕ) : Width (Integer.firstWidth u b) := by
  unfold Integer.firstWidth;split
  · exact hu
  exact Or.inl rfl
theorem selectionMono (hu : Width u) (hb : b < 11) (f : Frame g) :
    f.selection b u o ≤ f.selection b (Integer.firstWidth u b) o := by
  apply prod_le_prod
  · intro i _
    unfold Stage.price startRate
    split_ifs <;> positivity
  intro i _
  unfold Stage.price
  split_ifs <;> first | exact le_rfl | exact commonRate hu hb
theorem positiveCombo (s : ℕ) (f : Frame g) (tag : ℕ → ℕ → Bool)
    (F : Next) (nz : ∀ y j, 0 ≤ F y j) (r : ℕ) :
    0 ≤ Frame.combo b (f.atoms s) true
      (Mode.together o f tag (ordinaryPay b o.count.k r F) (extraPay b o.count.k F)) := by
  have hr : (0:ℚ) < radix b := by exact_mod_cast (limits b).1
  apply nonneg_of_mul_nonneg_right _ (show (0:ℚ)<(16*(radix b:ℚ))^Fintype.card f.Rest by positivity)
  rw [← Frame.collapse]
  refine sum_nonneg fun i _ => sum_nonneg fun z _ => ?_
  rw [Frame.splitCharge]
  apply mul_nonneg
  · simp only [adjusted,blankCopies,if_true]
    split <;> simp <;> positivity
  unfold Mode.together Mode.merged Mode.rebate Mode.fees fees
  split
  · exact add_nonneg (opNonneg F nz ..) (xpNonneg F nz ..)
  exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg (opNonneg F nz ..)
    (by split <;> norm_num))) (mul_nonneg (by norm_num) (xpNonneg F nz ..))
theorem widthMono (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (tag : ℕ → ℕ → Bool) (ht : validTag o.count.k tag)
    (F : Next) (nz : ∀ y j, 0 ≤ F y j) (r : ℕ) :
    blockSum u b (Fintype.card H) o.count tag F r ≤
    blockSum (Integer.firstWidth u b) b (Fintype.card H) o.count tag F r := by
  rw [←combineBlock o tag F r hu hb hq ht,←combineBlock o tag F r (firstValid hu b) hb hq ht,sameStart]
  exact sum_le_sum fun f _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (selectionMono o hu hb f) (positiveCombo o _ _ tag F nz r)) (by positivity)
#print axioms widthMono
end
end Short2755.Primary.RootGame.Alias29.Reentry
