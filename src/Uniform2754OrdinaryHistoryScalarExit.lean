import Uniform2754OrdinaryHistoryScalarRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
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

open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {z : ℚ}

theorem eightMasks : ∀ d : Fin 4,(Partial.missing d).card = 8 := by decide +kernel

def scalarExit (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
  fun i g => min (72*scalar (Fintype.card H))
    (max 0 (∑ m ∈ Partial.missing d,oneMask g u k z (stencil 7 x) (Partial.due i d m) m C))

theorem scalarCompare (hu : Width u) (h : domain 7 g) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) (x : Bits 4) (i : Bool) :
    Witness.maskedExit u d (costRows u (capped C)) x i g ≤ scalarExit u k z d C x i g := by
  apply le_min
  · apply max_le
    · exact mul_nonneg (by norm_num) (scalarPos _)
    apply le_trans (sum_le_sum (fun m _ => oneCap hu h hq (stencil 7 x) (Partial.due i d m) m C))
    rw [sum_const,eightMasks,nsmul_eq_mul]
    exact le_of_eq (by push_cast;ring)
  exact max_le_max le_rfl (sum_le_sum fun m _ => oneBound hu h hq k hz _ _ m C)

def scalarRaw (u k : ℕ) (z : ℚ) (d : Fin 4) (C : RowCost H) :=
  clipped u 7 (scalarExit u k z d C) k z (72*scalar (Fintype.card H))

theorem scalarBound (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H) :
    Witness.maskedRaw u d (costRows u (capped C)) ≤ scalarRaw u k z d C := by
  have p : 0 ≤ 72*scalar (Fintype.card H) := mul_nonneg (by norm_num) (scalarPos _)
  have lim (i : Bool) (v : H → Status) (_ : domain (7:Fin 11).val v) :
      (avg fun f => scalarExit u k z d C f i v) ≤ 72*scalar (Fintype.card H) := by
    rw [← avgConst (A:=Bits 4) (72*scalar (Fintype.card H))]
    exact avgMono (fun _ => min_le_left ..)
  apply le_trans _ (rawBound (b:=7) (Y:=scalarExit u k z d C) k hz hu hq p lim)
  unfold Witness.maskedRaw normalized numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rollCompare (b:=7) (fun _ h x i => scalarCompare hu h hq k hz d C x i) _ le_rfl
  intro j
  unfold rootGroup
  split <;> trivial

#print axioms scalarBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
