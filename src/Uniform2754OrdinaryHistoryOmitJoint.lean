import Uniform2754OrdinaryHistoryOmit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
    {m : Mask} {f : Fin 4 → Bool} {B E z : ℚ}

theorem baseAllowance {q : ℕ} (hq : q ≤ 28) (hE : 0 ≤ E) :
    allowance q 0 m 1 E ≤ E*(5/2)*(49/256:ℚ)^m.card := by
  apply (bound28 hq (by norm_num) hE).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hE) (by positivity)

theorem omitJoint (hu : Width u) (h : domain b g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (hz : 1 ≤ z) (hB : 0 ≤ B) (hE : 0 ≤ E)
    {V W : (H → Choice) → (H → Fin (radix b)) → ℚ}
    (cap : ∀ a : Labeling m H,∀ i : Choices g u b f (role a),∀ t,V (picked i) t ≤ B)
    (le : ∀ a : Labeling m H,∀ i : Choices g u b f (role a),∀ t,
      V (picked i) t ≤ W (picked i) t + E) :
    jointSum g u b f m defer V / (radix b:ℚ)^Fintype.card H ≤
    jointSum g u b f m defer (kept (b:=b) k m g W) / (radix b:ℚ)^Fintype.card H +
      (E*(5/2)+B*err k z)*(49/256:ℚ)^m.card := by
  let A := fun (r : H → Choice) (_ : H → Fin (radix b)) => if count g r < 0+m.card*2 then 0 else E
  let D := fun (r : H → Choice) (_ : H → Fin (radix b)) => if count g r < k+m.card*2 then 0 else B
  have pa := (pricedJoint (m:=m) (k:=0) (z:=1) (V:=A) hu (fun j => empty u b (h j))
    (by norm_num) hE f defer (fun _ _ => by unfold A;split;exact hE;exact le_rfl) (fun _ _ hr => if_pos hr)).trans (baseAllowance hq hE)
  have pd := (cheapJoint (m:=m) (k:=k) (V:=D) un hu (fun j => empty u b (h j))
    hz hB f defer (fun _ _ => by unfold D;split;exact hB;exact le_rfl)
    (fun r _ hr => if_pos hr)).trans (cheap28 hq hz hB)
  rw [add_mul,←add_assoc]
  apply le_trans _ (add_le_add (add_le_add le_rfl pa) pd)
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold jointSum
  simp only [←sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept A D
  rw [zero_add,if_neg (not_lt.mpr (obligated i))]
  split
  · simpa using le a i t
  simpa using (cap a i t).trans (le_add_of_nonneg_left hE)
#print axioms omitJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
