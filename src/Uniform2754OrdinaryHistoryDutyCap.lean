import Uniform2754OrdinaryHistoryMarks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
    {f : Fin 4 → Bool} {m : Mask} {z B : ℚ}

def rebate (m : Mask) := if m.Nonempty then (4:ℚ) else 1

theorem rebatePositive (m : Mask) : 0 < rebate m := by unfold rebate; split <;> norm_num

theorem adjusted (V : (H → Choice) → (H → Fin (radix b)) → ℚ) :
    jointSum g u b f m defer V =
    jointSum g u b f m (fun _ _ => false) (fun r t => V r t / couponFactor r 2 / rebate m) := by
  unfold jointSum
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  have e := productCoupon (picked i) g u b (onlyFour i)
  have r : couponFactor (picked i) 4 = rebate m := by simp [couponFactor,actualFour,rebate]
  rw [r] at e
  have o := rebatePositive m
  have p : 0 < couponFactor (picked i) 2 := by unfold couponFactor;split <;> norm_num
  dsimp only
  rw [←e]
  field_simp

theorem deferredCut (hu : Width u) (h : domain b g) (k : ℕ)
    (hz : 1 ≤ z) (hB : 0 ≤ B)
    {V : (H → Choice) → (H → Fin (radix b)) → ℚ}
    (cap : ∀ r t,V r t ≤ B) :
    jointSum g u b f m defer V / (radix b:ℚ)^Fintype.card H ≤
      jointSum g u b f m defer (kept (b:=b) k m g V) / (radix b:ℚ)^Fintype.card H +
        allowance (Fintype.card H) k m z (B/rebate m) := by
  have o := rebatePositive m
  rw [adjusted,adjusted (V:=kept (b:=b) k m g V)]
  let W := fun r t => V r t / couponFactor r 2 / rebate m
  have e : (fun r t => kept (b:=b) k m g V r t / couponFactor r 2 / rebate m)
      = kept (b:=b) k m g W := by
    funext r t
    unfold kept W
    split <;> simp
  rw [e]
  apply truncation hu (fun j => empty u b (h j)) hz (by positivity) f _
  intro r t
  have p : 1 ≤ couponFactor r 2 := by unfold couponFactor;split <;> norm_num
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right
    (cap r t) (by linarith : 0 ≤ couponFactor r 2)).trans (div_le_self hB p)) o.le

#print axioms adjusted
#print axioms deferredCut
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
