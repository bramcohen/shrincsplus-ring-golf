import Uniform2754OrdinaryHistoryCarrier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} {p : X → Path} {s : Fin 3}
    {A : Carrier p k r j s}

def capacity (A : Carrier p k r j s) := ∏ i,A.M i

theorem capacityPos (A : Carrier p k r j s) : 0 ≤ capacity A :=
  prod_nonneg (fun i _ => sparseNonneg p (A.old i))

theorem chainPos (x : Chain A) : 0 ≤ x.fee := factorNonneg ..

def box (T : Fin 3 → Finset X) : ℚ := ∏ i,((T i).card:ℚ)

theorem oneTag (i : Fin 3) (q : ℚ) : (∏ h : Fin 3, if h=i then q else 1) = q := by
  simp

theorem boxes1 (x : Chain A) :
    (∑ i,box fun h => if h=i then x.W h else A.S h) ≤
    (capacity A * x.fee) * ((top (far s) (near s) [x.goal.age]:ℚ)/2048^1) := by
  have hA := capacityPos A
  have hx := chainPos x
  rw [pow_one]
  apply oneLink p s x.goal (fun i => box fun h => if h=i then x.W h else A.S h) (by positivity)
  intro i u px
  unfold box
  apply le_trans (b:=∏ h,A.M h * (if h=i then u*x.fee else 1))
  · apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro h _
    by_cases ti : h=i
    · subst h
      simpa only [if_pos rfl,if_true,if_false,one_mul,mul_one,mul_assoc] using chainFee x px
    simpa only [if_neg ti,mul_one] using sparseCount (A.old h)
  simp only [prod_mul_distrib,oneTag,capacity]
  exact le_of_eq (by ring)

theorem boxes2 (x y : Chain A) :
    (∑ i,∑ l,if i ≠ l then box fun h => if h=i then x.W h else if h=l then y.W h else A.S h else 0) ≤
    (capacity A * x.fee * y.fee) * ((top (far s) (near s) [x.goal.age,y.goal.age]:ℚ)/2048^2) := by
  have hA := capacityPos A
  have hx := chainPos x
  have hy := chainPos y
  apply twoLinks p s x.goal y.goal (fun i l => box fun h => if h=i then x.W h else if h=l then y.W h else A.S h) (by positivity)
  intro i l ne u v px py
  unfold box
  apply le_trans (b:=∏ h,A.M h * (if h=i then u*x.fee else 1) * (if h=l then v*y.fee else 1))
  · apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro h _
    by_cases ti : h=i
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,if_true,if_false,one_mul,mul_one,mul_assoc] using chainFee x px
    by_cases tl : h=l
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,if_true,if_false,one_mul,mul_one,mul_assoc] using chainFee y py
    simpa only [if_neg ti,if_neg tl,mul_one] using sparseCount (A.old h)
  simp only [prod_mul_distrib,oneTag,capacity]
  exact le_of_eq (by ring)

theorem boxes3 (x y z : Chain A) :
    (∑ i,∑ l,∑ m,if i ≠ l ∧ l ≠ m ∧ i ≠ m then box fun h => if h=i then x.W h else if h=l then y.W h else if h=m then z.W h else A.S h else 0) ≤
    (capacity A * x.fee * y.fee * z.fee) * ((top (far s) (near s) [x.goal.age,y.goal.age,z.goal.age]:ℚ)/2048^3) := by
  have hA := capacityPos A
  have hx := chainPos x
  have hy := chainPos y
  have hz := chainPos z
  apply threeLinks p s x.goal y.goal z.goal (fun i l m => box fun h => if h=i then x.W h else if h=l then y.W h else if h=m then z.W h else A.S h) (by positivity)
  intro i l m ne u v w px py pz
  obtain ⟨ne,ne1,ne2⟩ := ne
  unfold box
  apply le_trans (b:=∏ h,A.M h * (if h=i then u*x.fee else 1) * (if h=l then v*y.fee else 1) * (if h=m then w*z.fee else 1))
  · apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro h _
    by_cases ti : h=i
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,ne1,Ne.symm ne1,ne2,Ne.symm ne2,if_true,if_false,one_mul,mul_one,mul_assoc] using chainFee x px
    by_cases tl : h=l
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,ne1,Ne.symm ne1,ne2,Ne.symm ne2,if_true,if_false,one_mul,mul_one,mul_assoc] using chainFee y py
    by_cases tm : h=m
    · subst h
      simpa only [if_pos rfl,ne,Ne.symm ne,ne1,Ne.symm ne1,ne2,Ne.symm ne2,if_true,if_false,one_mul,mul_one,mul_assoc] using chainFee z pz
    simpa only [if_neg ti,if_neg tl,if_neg tm,mul_one] using sparseCount (A.old h)
  simp only [prod_mul_distrib,oneTag,capacity]
  exact le_of_eq (by ring)

#print axioms boxes1
#print axioms boxes2
#print axioms boxes3
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
