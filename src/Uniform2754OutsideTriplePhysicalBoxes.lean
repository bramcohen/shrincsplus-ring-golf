import Uniform2754OutsideTriplePhysicalRoute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} {p : X → Path} {s : Fin 3}
    {A : Carrier p k r j s}

theorem boxes1 (x : Route A) :
    (∑ i,box fun h => if h=i then x.W h else A.S h) ≤
    (capacity A * x.fee) * ((top (far s) (near s) [x.goal.age]:ℚ)/2048^1) := by
  have hA := capacityPos A
  have hx := Route.nonneg x
  rw [pow_one]
  obtain ⟨u,qx,bx⟩ := x.bound
  apply le_trans _ (mul_le_mul_of_nonneg_left (oneFee qx) (mul_nonneg hA hx))
  unfold inj1
  simp only [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold box
  apply le_trans (b:=∏ h,A.M h * (if h=i then u i*x.fee else 1))
  · apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro h _
    by_cases ti : h=i
    · subst h
      simpa only [if_pos rfl,if_true,if_false,one_mul,mul_one,mul_assoc] using bx i
    simpa only [if_neg ti,mul_one] using sparseCount (A.old h)
  simp only [prod_mul_distrib,oneTag,capacity]
  exact le_of_eq (by ring)

theorem boxes2 (x y : Route A) :
    (∑ i,∑ l,if i ≠ l then box fun h => if h=i then x.W h else if h=l then y.W h else A.S h else 0) ≤
    (capacity A * x.fee * y.fee) * ((top (far s) (near s) [x.goal.age,y.goal.age]:ℚ)/2048^2) := by
  have hA := capacityPos A
  have hx := Route.nonneg x
  have hy := Route.nonneg y
  obtain ⟨u,qx,bx⟩ := x.bound
  obtain ⟨v,qy,byy⟩ := y.bound
  apply le_trans _ (mul_le_mul_of_nonneg_left (twoFee qx qy) (mul_nonneg (mul_nonneg hA hx) hy))
  unfold inj2
  simp only [mul_sum,mul_ite,mul_zero]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
  split
  case isFalse => exact le_rfl
  rename_i ne
  unfold box
  apply le_trans (b:=∏ h,A.M h * (if h=i then u i*x.fee else 1) * (if h=l then v l*y.fee else 1))
  · apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro h _
    by_cases ti : h=i
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,if_true,if_false,one_mul,mul_one,mul_assoc] using bx i
    by_cases tl : h=l
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,if_true,if_false,one_mul,mul_one,mul_assoc] using byy l
    simpa only [if_neg ti,if_neg tl,mul_one] using sparseCount (A.old h)
  simp only [prod_mul_distrib,oneTag,capacity]
  exact le_of_eq (by ring)

theorem boxes3 (x y z : Route A) :
    (∑ i,∑ l,∑ m,if i ≠ l ∧ l ≠ m ∧ i ≠ m then box fun h => if h=i then x.W h else if h=l then y.W h else if h=m then z.W h else A.S h else 0) ≤
    (capacity A * x.fee * y.fee * z.fee) * ((top (far s) (near s) [x.goal.age,y.goal.age,z.goal.age]:ℚ)/2048^3) := by
  have hA := capacityPos A
  have hx := Route.nonneg x
  have hy := Route.nonneg y
  have hz := Route.nonneg z
  obtain ⟨u,qx,bx⟩ := x.bound
  obtain ⟨v,qy,byy⟩ := y.bound
  obtain ⟨w,qz,bz⟩ := z.bound
  apply le_trans _ (mul_le_mul_of_nonneg_left (threeFee qx qy qz) (mul_nonneg (mul_nonneg (mul_nonneg hA hx) hy) hz))
  unfold inj3
  simp only [mul_sum,mul_ite,mul_zero]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => sum_le_sum fun m _ => ?_
  split
  case isFalse => exact le_rfl
  rename_i ne
  obtain ⟨ne,ne1,ne2⟩ := ne
  unfold box
  apply le_trans (b:=∏ h,A.M h * (if h=i then u i*x.fee else 1) * (if h=l then v l*y.fee else 1) * (if h=m then w m*z.fee else 1))
  · apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro h _
    by_cases ti : h=i
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,ne1,Ne.symm ne1,ne2,Ne.symm ne2,if_true,if_false,one_mul,mul_one,mul_assoc] using bx i
    by_cases tl : h=l
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,ne1,Ne.symm ne1,ne2,Ne.symm ne2,if_true,if_false,one_mul,mul_one,mul_assoc] using byy l
    by_cases tm : h=m
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,ne1,Ne.symm ne1,ne2,Ne.symm ne2,if_true,if_false,one_mul,mul_one,mul_assoc] using bz m
    simpa only [if_neg ti,if_neg tl,if_neg tm,mul_one] using sparseCount (A.old h)
  simp only [prod_mul_distrib,oneTag,capacity]
  exact le_of_eq (by ring)

#print axioms boxes1
#print axioms boxes2
#print axioms boxes3
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
