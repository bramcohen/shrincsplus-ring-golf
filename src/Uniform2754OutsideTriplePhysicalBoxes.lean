import Uniform2754OutsideTriplePhysicalAlternate
import Uniform2754OutsideTriplePhysicalFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {X : Type} {k : Fin 3} {j d : ℕ} {x r : Ticket} {s : Fin 3} {p : X → Path}

def First.head (h : First j k r x d) : Head k r j :=
  ⟨Event.path k x,d,d,h.1.1,fun _ => h.1.2.2,le_rfl,h.1.2.1⟩

structure Route (A : Carrier p k r j s) where
  goal : Head k r j
  tail : List Partial.Pin
  good : Partial.valid (j+1+goal.d) tail
  W : Fin 3 → Finset X
  sub : ∀ i,W i ⊆ A.S i
  land : ∀ i,∀ v ∈ W i,(p v).site (j+1+goal.d) = goal.path.site (j+1+goal.d)
  follow : ∀ i,∀ v ∈ W i,Partial.visits (p v) tail

def route (A : Carrier (Event.path k) k r j s) (g : Head k r j) (tail : List Partial.Pin)
    (ok : Partial.valid (j+1+g.d) tail) : Route A where
  goal := g
  tail := tail
  good := ok
  W := fun i => (A.S i).filter fun v =>
    First j k r v g.d ∧ (Event.path k v).site (j+1+g.d) = g.path.site (j+1+g.d) ∧
    Partial.visits (Event.path k v) tail
  sub := fun _ => filter_subset _ _
  land := fun _ _ hv => (mem_filter.mp hv).2.2.1
  follow := fun _ _ hv => (mem_filter.mp hv).2.2.2

theorem First.mem_route (h : First j k r x d)
    {A : Carrier (Event.path k) k r j s} {i : Fin 3} (hx : x ∈ A.S i)
    {tail : List Partial.Pin} (ok : Partial.valid (j+1+d) tail)
    (visits : Partial.visits (Event.path k x) tail) :
    x ∈ (route A h.head tail ok).W i :=
  mem_filter.mpr ⟨hx,h,rfl,visits⟩

variable {A : Carrier p k r j s}
def Route.fee (z : Route A) := Partial.factor (j+1+z.goal.d) z.tail
theorem Route.nonneg (z : Route A) : 0 ≤ z.fee := factorNonneg ..

/-- One endpoint vector, common to all possible source labels. -/
theorem Route.bound (z : Route A) :
    ∃ q : Probability, quoted (far s) (near s) z.goal.age q ∧
      ∀ i, ((z.W i).card:ℚ) ≤ A.M i*q i*z.fee := by
  obtain ⟨y,hy,hw,stop⟩ := z.goal.lands
  refine ⟨_,z.goal.quote s A.bit hy hw,?_⟩
  intro i
  apply Partial.chain _ (z.land i) z.tail z.good (z.follow i)
  let a := level (far s) (near s) i
  have lo := z.goal.low
  have lim := z.goal.limit
  have ha := (shapes s).1
  have hc := (shapes s).2.1
  have le : a ≤ z.goal.d := by
    unfold a
    fin_cases i
    · exact show far s ≤ z.goal.d by omega
    · exact show 1 ≤ z.goal.d by omega
    exact show near s+1 ≤ z.goal.d by omega
  have e : a+(z.goal.d-a)=z.goal.d := by omega
  have v : j+1+a+(z.goal.d-a)=j+1+z.goal.d := by omega
  have old : Sparse p blank (A.S i) (j+1+a) (A.M i) := A.old i
  have b := flightSparse (a:=a) (n:=z.goal.d-a) (y:=y)
    (x:=startSite (near s) A.bit.toNat i) old (z.sub i)
    (fun l hl => A.loc i l (z.sub i hl))
    (fun l hl => by rw [e,v,z.land i l hl];exact stop) hy (by omega)
  rw [v] at b
  unfold a at b
  fin_cases i <;> exact b

#print axioms First.mem_route
#print axioms Route.bound
end

open Finset Contacts Cover Batch Paths Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
