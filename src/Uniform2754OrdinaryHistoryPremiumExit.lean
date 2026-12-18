import Uniform2754OrdinaryHistoryPremiumPlain
import Uniform2754OrdinaryHistoryPremiumRoll
import Uniform2754OrdinaryHistoryScalarExit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {z : ℚ}

def cheapOne (g : H → Status) (u k : ℕ) (z : ℚ) (f : Fin 4 → Bool)
    (l m : Mask) (C : RowCost H) :=
  jointSum g u 7 f l defer (kept (b:=7) k l g (afterCost 7 m (cheapLast u k z C m) g)) /
    (radix 7:ℚ)^Fintype.card H + cheapAllowance (Fintype.card H) k l z
      (3*scalar (Fintype.card H)/rebate l)

theorem cheapOneBound (un : unique g) (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28) (k : ℕ)
    (hz : 1 ≤ z) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :
    trueMask g u f l m C ≤ cheapOne g u k z f l m C := by
  let F := cheapLast u k z C m g
  let B := 3*scalar (Fintype.card H)
  have nn : 0 ≤ B := mul_nonneg (by norm_num) (scalarPos _)
  let V := afterCost 7 m (costRows u (capped C) m) g
  let R := fun r t => min B (V r t)
  have cap := cheapLastBound un hu h hq k hz f l m C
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
  apply (cheapDefer (m:=l) (f:=f) un hu h k hz nn (V:=R) (fun _ _ => min_le_left ..)).trans
  unfold cheapOne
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

#print axioms cheapOneBound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {z : ℚ}

def cheapExit (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
  fun i g => min (72*scalar (Fintype.card H))
    (if unique g then max 0 (∑ m ∈ Partial.missing d,cheapOne g u k z (stencil 7 x) (Partial.due i d m) m C) else 72*scalar (Fintype.card H))

theorem cheapCompare (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u (capped C)) x i g ≤ cheapExit u k z d C x i g := by
  have cap : Witness.maskedExit u d (costRows u (capped C)) x i g ≤ 72*scalar (Fintype.card H) := by
    apply max_le
    · exact mul_nonneg (by norm_num) (scalarPos _)
    apply le_trans (sum_le_sum (fun m _ => oneCap hu h hq (stencil 7 x) (Partial.due i d m) m C))
    rw [sum_const,eightMasks,nsmul_eq_mul]
    exact le_of_eq (by push_cast;ring)
  apply le_min cap
  split
  · rename_i un
    exact max_le_max le_rfl (sum_le_sum fun m _ => cheapOneBound un hu h hq k hz _ _ m C)
  exact cap

def cheapRaw (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) :=
  cheapClipped u 7 (cheapExit u k z d C) k z (72*scalar (Fintype.card H))

theorem cheapBound (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) :
    Witness.maskedRaw u d (costRows u (capped C)) ≤ cheapRaw u k z d C := by
  have p : 0 ≤ 72*scalar (Fintype.card H) := mul_nonneg (by norm_num) (scalarPos _)
  have lim (i : Bool) (v : H → Status) (_ : domain (7:Fin 11).val v) :
      (avg fun f => cheapExit u k z d C f i v) ≤ 72*scalar (Fintype.card H) := by
    rw [← avgConst (A:=Bits 4) (72*scalar (Fintype.card H))]
    exact avgMono (fun _ => min_le_left ..)
  apply le_trans _ (cheapRawBound (b:=7) (Y:=cheapExit u k z d C) k hz hu hq p lim)
  unfold Witness.maskedRaw normalized numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rollCompare (b:=7) (fun _ h x i => cheapCompare hu h hq k hz d C x i) _ le_rfl
  intro j
  unfold rootGroup
  split <;> trivial

#print axioms cheapBound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
