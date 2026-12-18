import Uniform2754OrdinaryHistoryScalarRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {z : ℚ}

def oneMask (g : H → Status) (u k : ℕ) (z : ℚ) (f : Fin 4 → Bool)
    (l m : Mask) (C : RowCost H) :=
  jointSum g u 7 f l defer (kept (b:=7) k l g (afterCost 7 m (scalarLast u k z C m) g)) /
    (radix 7:ℚ)^Fintype.card H + allowance (Fintype.card H) k l z
      (3*scalar (Fintype.card H)/rebate l)

def trueMask (g : H → Status) (u : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :=
  jointSum g u 7 f l defer (afterCost 7 m (costRows u (capped C) m) g) /
    (radix 7:ℚ)^Fintype.card H

theorem oneBound (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28) (k : ℕ)
    (hz : 1 ≤ z) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    trueMask g u f l m C ≤ oneMask g u k z f l m C := by
  let F := scalarLast u k z C m g
  let B := 3*scalar (Fintype.card H)
  have nn : 0 ≤ B := mul_nonneg (by norm_num) (scalarPos _)
  let V := afterCost 7 m (costRows u (capped C) m) g
  let R := fun r t => min B (V r t)
  have cap := scalarLastBound hu h hq k hz f l m C
  have eq : jointSum g u 7 f l defer V = jointSum g u 7 f l defer R := by
    unfold jointSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
    have lim : F (picked i) ≤ B := min_le_left ..
    have le : V (picked i) t ≤ B := afterBound (m:=m) (g:=g)
      (V:=costRows u (capped C) m) nn (picked i) t ((cap a i).trans lim)
    exact congrArg (fun x => (∏ j,cost (g j) u 7 (defer (picked i) j) (picked i j))*x)
      (min_eq_right le).symm
  change jointSum g u 7 f l defer V / _ ≤ _
  rw [eq]
  apply (deferredCut (m:=l) (f:=f) hu h k hz nn (V:=R) (fun _ _ => min_le_left ..)).trans
  unfold oneMask
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold jointSum
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept
  split
  · exact (min_le_right B (V (picked i) t)).trans (mul_le_mul_of_nonneg_left (cap a i)
      (nonnegAvg (fun y => matchesMask 7 m (picked i) t y)))
  exact le_rfl

theorem oneCap (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    trueMask g u f l m C ≤ 9*scalar (Fintype.card H) := by
  apply (oneBound hu h hq 0 (z:=1) (by norm_num) f l m C).trans
  unfold oneMask
  have nil (V : (H → Choice) → (H → Fin (radix 7)) → ℚ) :
      jointSum g u 7 f l defer (kept (b:=7) 0 l g V) = 0 := by
    unfold jointSum
    refine sum_eq_zero fun a _ => sum_eq_zero fun e _ => sum_eq_zero fun t _ => ?_
    simp only [kept,zero_add,if_neg (not_lt.mpr (obligated e)),mul_zero]
  rw [nil,zero_div,zero_add]
  have p := scalarPos (Fintype.card H)
  have e : 1 ≤ rebate l := by unfold rebate;split <;> norm_num
  apply (bound28 hq (by norm_num) (by positivity)).trans
  have q : (49/256:ℚ)^l.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply (mul_le_of_le_one_right (by positivity) q).trans
  have low := div_le_self (mul_nonneg (by norm_num : (0:ℚ) ≤ 3) p) e
  apply (mul_le_mul_of_nonneg_right low (by positivity)).trans
  norm_num
  linarith

#print axioms oneBound
#print axioms oneCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
