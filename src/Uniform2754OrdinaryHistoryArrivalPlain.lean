import Uniform2754OrdinaryHistoryArrivalMaximum
import Uniform2754OrdinaryHistoryBucketWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
    {F : (H → Run) → ℚ} {B z : ℚ}

theorem uniqueMenu (v : Status) (u b : ℕ) : (Paired.menu v u b).Nodup := by
  have ok : ∀ i : Fin 5,(Run.dark :: active i.val).Nodup := by decide +kernel
  unfold Paired.menu
  split
  · decide +kernel
  exact ok ⟨starts u b,by unfold starts;split_ifs <;> omega⟩

theorem plainFactor {v : Status} (hu : Width u) (h : regular b v) (hz : 0 ≤ z) :
    ∑ r ∈ (Paired.menu v u b).toFinset, single u b z none v (.plain r) ≤ 1+z/32 := by
  have eq : (∑ r ∈ (Paired.menu v u b).toFinset, single u b z none v (.plain r)) =
      factor u b z none v (fun _ => false) := by
    rw [List.sum_toFinset _ (uniqueMenu ..),asList,offers,List.map_map]
    rfl
  rw [eq]
  cases he : v.live with
  | false => exact free hu (empty u b h) hz he _
  | true =>
    have e : v=.centered := by cases v <;> simp [Status.live] at he ⊢
    rw [e,center]
    linarith

def plainKeep (u b k : ℕ) (g : H → Status) (F : (H → Run) → ℚ) :=
  ∑ r ∈ available u b g,(∏ j,fee u b (g j) (r j))*
    (if count g (Choice.plain ∘ r) < k then F r else 0)

theorem plainBound (hu : Width u) (h : domain b g) (hz : 1 ≤ z)
    (hB : 0 ≤ B) (cap : ∀ r ∈ available u b g,F r ≤ B) :
    totalFee u b g F ≤ plainKeep u b k g F + B/z^k * (1+z/32)^Fintype.card H := by
  have zp : 0 < z := by linarith
  let D := fun j r => single u b z none (g j) (.plain r)
  have pos (j r) : 0 ≤ D j r := by
    unfold D single
    exact mul_nonneg (costPos ..) (by split <;> positivity)
  have e : (∑ r ∈ available u b g,∏ j,D j (r j)) ≤ (1+z/32)^Fintype.card H := by
    unfold available
    rw [←prod_univ_sum,←card_univ,←prod_const]
    exact prod_le_prod (fun j _ => sum_nonneg (fun r _ => pos j r))
      (fun j _ => plainFactor hu (h j) zp.le)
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

#print axioms plainBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
