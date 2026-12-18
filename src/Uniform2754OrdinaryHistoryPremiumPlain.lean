import Uniform2754OrdinaryHistoryPremiumJoint
import Uniform2754OrdinaryHistoryScalarRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
    {F : (H → Run) → ℚ} {B z : ℚ}

theorem cheapPlainFactor {j : H} (hu : Width u) (h : regular b (g j)) (hz : 0 ≤ z) :
    ∑ r ∈ (Paired.menu (g j) u b).toFinset, single u b z none (g j) (.plain r) ≤ (1+z/128)*bump g b j := by
  have eq : (∑ r ∈ (Paired.menu (g j) u b).toFinset, single u b z none (g j) (.plain r)) =
      factor u b z none (g j) (fun _ => false) := by
    rw [List.sum_toFinset _ (uniqueMenu ..),asList,offers,List.map_map]
    rfl
  rw [eq]
  cases he : (g j).live with
  | false => exact freeCheap (g:=g) (j:=j) (Z:=fun _ => (∅ : Finset Empty)) (M:=fun _ => 0) hu (empty u b h) hz he _
  | true =>
    have e : g j=.centered := by cases t : g j <;> simp [t,Status.live] at he ⊢
    rw [e,center]
    exact one_le_mul_of_one_le_of_one_le (by linarith) bumpLower

theorem cheapPlain (un : unique g) (hu : Width u) (h : domain b g) (hz : 1 ≤ z)
    (hB : 0 ≤ B) (cap : ∀ r ∈ available u b g,F r ≤ B) :
    totalFee u b g F ≤ plainKeep u b k g F + B/z^k * ((1+z/128)^Fintype.card H * 64) := by
  have zp : 0 < z := by linarith
  let D := fun j r => single u b z none (g j) (.plain r)
  have pos (j r) : 0 ≤ D j r := by
    unfold D single
    exact mul_nonneg (costPos ..) (by split <;> positivity)
  have e : (∑ r ∈ available u b g,∏ j,D j (r j)) ≤ ((1+z/128)^Fintype.card H * 64) := by
    unfold available
    apply le_trans _ (mul_le_mul_of_nonneg_left (bumpUpper un b) (by positivity))
    rw [←prod_univ_sum,←card_univ,←prod_const,←prod_mul_distrib]
    exact prod_le_prod (fun j _ => sum_nonneg (fun r _ => pos j r))
      (fun j _ => cheapPlainFactor (g:=g) (j:=j) hu (h j) zp.le)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by positivity)))
  unfold totalFee plainKeep
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (prod_nonneg fun j _ => pos j _))
  rename_i hcount
  rw [mul_zero,zero_add]
  have p : (∏ j,fee u b (g j) (r j))*z^k ≤ ∏ j,D j (r j) := by
    unfold D single
    rw [prod_mul_distrib,←prod_filter,prod_const]
    apply mul_le_mul (prod_le_prod (fun _ _ => costPos ..) (fun _ _ => markCost ..)) _
      (by positivity) (prod_nonneg fun _ _ => costPos ..)
    apply pow_le_pow_right₀ hz
    simpa only [count,extra,Function.comp_apply,true_and] using not_lt.mp hcount
  calc
    _ ≤ (∏ j,fee u b (g j) (r j))*B :=
      mul_le_mul_of_nonneg_left (cap r hr) (prod_nonneg fun _ _ => costPos ..)
    _ = B/z^k*((∏ j,fee u b (g j) (r j))*z^k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)

#print axioms cheapPlain

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u k : ℕ} {g : H → Status}
    {z : ℚ} {m : Mask} {C : RowCost H}

def cheapLast (u k : ℕ) (z : ℚ) (C : RowCost H) : Strategy H :=
  fun m g r =>
    let v := afterwards 7 g defer r
    let F := capped C m g r
    let B := scalar (Fintype.card H)
    min (3*B) (plainKeep u 8 k v F + B / z^k * ((1+z/128)^Fintype.card H * 64))

theorem cheapLastBound (un : unique g) (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H)
    (a : Labeling l H) (i : Choices g u 7 f (role a)) :
    costRows u (capped C) m g (picked i) ≤ cheapLast u k z C m g (picked i) :=
  le_min (totalCap hu (next h i) hq (fun _ _ => min_le_right ..))
    (cheapPlain (retainUnique h un i) hu (next h i) hz (scalarPos _) (fun _ _ => min_le_right ..))

#print axioms cheapLastBound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
