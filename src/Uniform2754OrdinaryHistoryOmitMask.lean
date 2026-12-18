import Uniform2754OrdinaryHistoryOmitJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status} {z : ℚ}

def lastKept (u k : ℕ) (C : RowCost H) : Strategy H :=
  fun m g r => plainKeep u 8 k (afterwards 7 g defer r) (limitedRow C m g r)

def maskKept (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :=
  jointSum g u 7 f l defer (kept (b:=7) k l g (afterCost 7 m (lastKept u k C m) g)) /
    (radix 7:ℚ)^Fintype.card H

def maskUnit (g : H → Status) (u : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :=
  jointSum g u 7 f l defer (afterCost 7 m (costRows u (limitedRow C) m) g) /
    (radix 7:ℚ)^Fintype.card H

theorem maskLimit (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H)
    (a : Labeling l H) (i : Choices g u 7 f (role a)) (t : H → Fin (radix 7)) :
    afterCost 7 m (costRows u (limitedRow C) m) g (picked i) t ≤ 3 :=
  afterBound (by norm_num) _ _ (unitTotal hu (next h i) hq (fun _ _ => min_le_right ..))

theorem maskNine (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    maskUnit g u f l m C ≤ 9 := by
  let A := fun (r : H → Choice) (_ : H → Fin (radix 7)) => if count g r < 0+l.card*2 then (0:ℚ) else 3
  have ha := (pricedJoint (m:=l) (k:=0) (z:=1) (V:=A) hu (fun j => empty u 7 (h j))
    (by norm_num) (by norm_num : (0:ℚ) ≤ 3) f defer
    (fun _ _ => by unfold A;split <;> norm_num) (fun _ _ hr => if_pos hr)).trans
      (baseAllowance hq (by norm_num))
  apply le_trans _ (ha.trans ((mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold A
  rw [zero_add,if_neg (not_lt.mpr (obligated i))]
  exact maskLimit hu h hq f l m C a i t

theorem omitMask (hu : Width u) (h : domain 7 g) (un : unique g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    maskUnit g u f l m C ≤ maskKept g u k f l m C + 6*err k z := by
  have p : 0 ≤ err k z := errPos hz
  unfold maskUnit maskKept
  apply le_trans (omitJoint (k:=k) hu h un hq hz (by norm_num : (0:ℚ) ≤ 3) p
    (maskLimit hu h hq f l m C) (W:=afterCost 7 m (lastKept u k C m) g) ?_)
  · apply add_le_add le_rfl
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    linarith
  intro a i t
  have v : costRows u (limitedRow C) m g (picked i) ≤ lastKept u k C m g (picked i) + err k z := by
    have zp : 0 < z := by linarith
    apply (cheapPlain (k:=k) (retainUnique h un i) hu (next h i) hz zero_le_one
      (fun _ _ => min_le_right ..)).trans
    apply add_le_add le_rfl
    unfold err
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) hq) (by norm_num)) (by positivity)
  let A := fun y => matchesMask 7 m (picked i) t y
  apply (mul_le_mul_of_nonneg_left v (nonnegAvg A)).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left p (avgOne fun _ => by unfold Masks.ind;split <;> norm_num))

#print axioms maskNine
#print axioms omitMask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
