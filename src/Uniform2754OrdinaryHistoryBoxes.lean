import Uniform2754OrdinaryHistoryLinks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


section
theorem determined {f : FrameOf} {x y : Site} {a : ℕ} {z : ℤ}
    (h : f.atSite a x z) (g : f.atSite a y z) : x=y := by
  apply Fin.ext
  cases e : f.reverse <;> simp [FrameOf.atSite,Geometry.same,Geometry.orient,e] at h g <;> omega

variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} {p : X → Path} {s : Fin 3}

def arrival (j : ℕ) (s i : Fin 3) := j+1+level (far s) (near s) i

structure Carrier (p : X → Path) (k : Fin 3) (r : Ticket) (j : ℕ) (s : Fin 3) where
  bit : Bool
  S : Fin 3 → Finset X
  M : Fin 3 → ℚ
  old : ∀ i,Sparse p blank (S i) (arrival j s i) (M i)
  loc : ∀ i,∀ l ∈ S i,(firstFrame k r j).atSite (level (far s) (near s) i)
    ((p l).site (arrival j s i)) (startSite (near s) bit.toNat i)

def source {u b : ℕ} {key : X → Fin u} (bit : Bool)
    (T S : Fin 3 → Finset X) (M : Fin 3 → ℚ) (g : Fin 3 → Status)
    (hw : ((Event.path k r).site 0).val < u)
    (old : ∀ i,Paired.History p key (Event.path k r) (T i) b (M i) (g i))
    (sub : ∀ i,S i ⊆ T i) (ne : ∀ i,(S i).Nonempty)
    (times : ∀ i,Partial.ready b (arrival j s i) (g i) ∧ arrival j s i ≤ 44)
    (loc : ∀ i,∀ l ∈ S i,(firstFrame k r j).atSite (level (far s) (near s) i)
      ((p l).site (arrival j s i)) (startSite (near s) bit.toNat i)) :
    Carrier p k r j s where
  bit := bit
  S := S
  M := fun i => M i * Partial.startPin u b (arrival j s i) (g i)
  old := by
    intro i
    obtain ⟨l,h⟩ := ne i
    exact Partial.initialPin hw (old i) (sub i) (times i).1 (times i).2
      (fun a ha => determined (loc i a ha) (loc i l h))
  loc := loc

structure Chain (A : Carrier p k r j s) where
  goal : Destination k r j
  agree : goal.bit=A.bit
  tail : List Partial.Pin
  good : Partial.valid (j+1+goal.d) tail
  W : Fin 3 → Finset X
  sub : ∀ i,W i ⊆ A.S i
  land : ∀ i,∀ v ∈ W i,(p v).site (j+1+goal.d) = goal.path.site (j+1+goal.d)
  follow : ∀ i,∀ v ∈ W i,Partial.visits (p v) tail

variable {A : Carrier p k r j s}

def Chain.fee (x : Chain A) := Partial.factor (j+1+x.goal.d) x.tail

theorem factorNonneg (t : ℕ) (l : List Partial.Pin) : 0 ≤ Partial.factor t l := by
  induction l generalizing t with
  | nil => simp [Partial.factor]
  | cons a l ih =>
    rw [Partial.factor]
    exact mul_nonneg (by unfold Partial.siteRate;positivity) (ih _)

theorem chainFee (x : Chain A) {i : Fin 3} {q : ℚ} (h : Pays p s x.goal i q) :
    ((x.W i).card:ℚ) ≤ A.M i*q*x.fee := by
  have loc := A.loc i
  rw [←x.agree] at loc
  have b := h (A.S i) (x.W i) (A.M i) (A.old i) (x.sub i)
    (fun l hl => loc l (x.sub i hl)) (x.land i)
  exact Partial.chain b (x.land i) x.tail x.good (x.follow i)
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
