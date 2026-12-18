import Alias29ContactsPairGhost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10200
variable {H : Type} [Fintype H] [DecidableEq H]

def ordered : ((Bool ↪ H) ⊕ H) ≃ H × H where
  toFun := Sum.elim (fun e => (e false,e true)) (fun j => (j,j))
  invFun x := if h : x.1=x.2 then .inr x.1 else
    .inl ⟨fun d => if d then x.2 else x.1,by
      intro a b;cases a <;> cases b <;> simp [h,Ne.symm h]⟩
  left_inv x := by
    cases x with
    | inr h => simp
    | inl e =>
      dsimp only [Sum.elim_inl]
      rw [dif_neg (show e false ≠ e true from fun h => Bool.false_ne_true (e.injective h))]
      apply congrArg Sum.inl
      ext d;cases d <;> rfl
  right_inv x := by
    dsimp only
    split
    · rename_i t;exact Prod.ext rfl t
    rfl

theorem allPairs (f : H → ℚ) :
    (∑ e : Bool ↪ H, f (e false)*f (e true)) = (∑ j,f j)^2 - ∑ j,(f j)^2 := by
  apply eq_sub_of_add_eq
  have h := (ordered (H:=H)).sum_comp (fun y => f y.1 * f y.2)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  simp only [sq,mul_sum,sum_mul]
  rw [sum_comm] at h
  exact h

variable (g : H → Status)
theorem assignment (e : Bool ↪ H) :
    (∏ j, endRate (g j) (lastRole e j)) =
      (g (e false)).pairRate * (g (e true)).pairRate := by
  have t (j : H) : endRate (g j) (lastRole e j) =
      (if j=e false then (g j).pairRate else 1) * (if j=e true then (g j).pairRate else 1) := by
    have y : e false ≠ e true := fun h => Bool.false_ne_true (e.injective h)
    by_cases h : j=e false
    · simp [lastRole,h,y,endRate]
    by_cases l : j=e true
    · simp [lastRole,h,l,endRate,Ne.symm y]
    simp [lastRole,h,l,endRate]
  simp_rw [t]
  rw [prod_mul_distrib]
  simp

def pairFee := (∑ j, (g j).pairRate)^2 - ∑ j, (g j).pairRate^2

theorem finalPair (d seen : Bool) :
    finalFee d true seen g ≤ pairFee g * withInner g d := by
  rw [pairFee,←allPairs (fun j => (g j).pairRate),sum_mul,finalFee,if_pos rfl]
  apply sum_le_sum
  intro e _
  rw [roleFee,assignment]
  exact mul_le_mul_of_nonneg_left (terminalIncrease g e d)
    (mul_nonneg (Status.pairPos _) (Status.pairPos _))

#print axioms finalPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
