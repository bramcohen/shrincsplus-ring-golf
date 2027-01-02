import Uniform2754OrdinaryHistoryWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
section
open Finset Contacts Cover Batch Paths
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {w a : Path} {f : FrameOf} {d t i j : ℕ}

theorem sharedNear {x y : Site}
    (left : f.atSite i x (1024+size i)) (right : f.atSite i y (size i)) :
    step x (f.turnBit true) = step y (f.turnBit false) := by
  have l := f.stepSite left true
  have r := f.stepSite right false
  apply Fin.ext
  cases h : f.reverse <;>
    simp only [FrameOf.atSite,Geometry.same,orient,h,if_true,Bool.false_eq_true,if_false,
      Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero] at l r <;> omega

theorem residue (f : FrameOf) (d : ℕ) (x : Site) : ∃ y : ℕ,y < 2049 ∧ f.atSite d x y := by
  let z := orient f.reverse f.site.val x.val d
  refine ⟨(z%2049).toNat,by omega,?_⟩
  change z%2049=(((z%2049).toNat:ℤ)%2049)
  omega

theorem legalAt (origin : f.atSite 0 (w.site t) 1)
    (hd : 2 ≤ d) (bit : Bool) (early : d ≤ 9 → bit=false ∧ Demand a w (t+d)) :
    ∃ y : ℕ, legal d bit.toNat y ∧ f.atSite d (a.site (t+d)) y := by
  have b : bit.toNat ≤ 1 := by cases bit <;> decide
  by_cases h : d ≤ 9
  · obtain ⟨rfl,e⟩ := early h
    obtain ⟨y,m,v⟩ := demandWindow origin (by omega : 1 ≤ d) e
    have low : 2^d ≤ 512 := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (by decide)
    have lim : y < 2049 := by unfold window at m;rw [pow_succ] at m;omega
    exact ⟨y,⟨hd,b,lim,fun _ => ⟨rfl,m⟩⟩,v⟩
  obtain ⟨y,m,v⟩ := residue f d (a.site (t+d))
  exact ⟨y,⟨hd,b,m,fun z => (h z).elim⟩,v⟩

theorem request {X : Type} (p : X → Path) (k : Fin 3) (r : Ticket)
    (s : Fin 3) (hd : 2 ≤ d) (bit : Bool)
    (early : d ≤ 9 → bit=false ∧ Demand a (Event.path k r) (j+1+d))
    {age : ℕ} (lo : age ≤ d) (limit : j+1+d ≤ 44) :
    ∃ u ∈ choices (far s) (near s) (clip age),∀ (i : Fin 3) (S T : Finset X) (M : ℚ),
      Sparse p blank S (j+1+level (far s) (near s) i) M → T ⊆ S →
      (∀ l ∈ T,(firstFrame k r j).atSite (level (far s) (near s) i)
        ((p l).site (j+1+level (far s) (near s) i)) (startSite (near s) bit.toNat i)) →
      (∀ l ∈ T,(p l).site (j+1+d) = a.site (j+1+d)) →
      Sparse p blank T (j+1+d) (M * charge u i) := by
  obtain ⟨y,e,dest⟩ := legalAt (anchor k r j) hd bit early
  obtain ⟨u,hu,pay⟩ := headFamily (shapes s) e lo limit (firstFrame k r j) p
  refine ⟨u,hu,?_⟩
  intro i S T M old sub start stop
  exact pay i S T M old sub start (fun l hl => by rw [stop l hl];exact dest)

#print axioms sharedNear
#print axioms request
end

open _root_.Alias29.Digest (Ticket)
open scoped Classical
structure Destination (k : Fin 3) (r : Ticket) (j : ℕ) where
  path : Path
  d : ℕ
  age : ℕ
  bit : Bool
  low : 2 ≤ d
  first : d ≤ 9 → bit=false ∧ Demand path (Event.path k r) (j+1+d)
  ready : age ≤ d
  valid : j+1+d ≤ 44

variable {X : Type} {k : Fin 3} {r : Ticket} {j : ℕ} (p : X → Path) (s : Fin 3)
def Pays (v : Destination k r j) (i : Fin 3) (q : ℚ) :=
  ∀ (S T : Finset X) (M : ℚ),
    Sparse p blank S (j+1+level (far s) (near s) i) M → T ⊆ S →
    (∀ l ∈ T,(firstFrame k r j).atSite (level (far s) (near s) i)
      ((p l).site (j+1+level (far s) (near s) i)) (startSite (near s) v.bit.toNat i)) →
    (∀ l ∈ T,(p l).site (j+1+v.d) = v.path.site (j+1+v.d)) →
    Sparse p blank T (j+1+v.d) (M*q)

theorem priceAt (x : Destination k r j) :
    ∃ a ∈ choices (far s) (near s) (clip x.age),∀ i,Pays p s x i (charge a i) :=
  request p k r s x.low x.bit x.first x.ready x.valid

variable {B : ℚ}

theorem oneLink (x : Destination k r j) (C : Fin 3 → ℚ)
    (h : 0 ≤ B) (le : ∀ i q,Pays p s x i q → C i ≤ B*q) :
    (∑ i,C i) ≤ B*((top (far s) (near s) [x.age]:ℚ)/2048) := by
  obtain ⟨a,ha,v⟩ := priceAt p s x
  apply le_trans (sum_le_sum (fun i _ => le i _ (v i)))
  rw [←mul_sum,←inj1,oneEq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (fee1 ⟨a,ha,le_rfl,le_rfl,le_rfl⟩)) (by norm_num)) h

theorem twoLinks (x y : Destination k r j) (C : Fin 3 → Fin 3 → ℚ)
    (h : 0 ≤ B) (le : ∀ i l,i ≠ l → ∀ q v,Pays p s x i q → Pays p s y l v →
      C i l ≤ B*(q*v)) :
    (∑ i,∑ l,if i ≠ l then C i l else 0) ≤
      B*((top (far s) (near s) [x.age,y.age]:ℚ)/2048^2) := by
  obtain ⟨a,ha,u⟩ := priceAt p s x
  obtain ⟨b,hb,v⟩ := priceAt p s y
  apply le_trans (b:=B*inj2 (charge a) (charge b))
  · unfold inj2
    simp only [mul_sum,mul_ite,mul_zero]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    split
    · exact le _ _ (by assumption) _ _ (u i) (v l)
    exact le_rfl
  rw [twoEq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (fee2 ⟨a,ha,le_rfl,le_rfl,le_rfl⟩ ⟨b,hb,le_rfl,le_rfl,le_rfl⟩)) (by norm_num)) h

theorem threeLinks (x y z : Destination k r j) (C : Fin 3 → Fin 3 → Fin 3 → ℚ)
    (h : 0 ≤ B) (le : ∀ i l m,i ≠ l ∧ l ≠ m ∧ i ≠ m → ∀ q v w,
      Pays p s x i q → Pays p s y l v → Pays p s z m w → C i l m ≤ B*(q*v*w)) :
    (∑ i,∑ l,∑ m,if i ≠ l ∧ l ≠ m ∧ i ≠ m then C i l m else 0) ≤
      B*((top (far s) (near s) [x.age,y.age,z.age]:ℚ)/2048^3) := by
  obtain ⟨a,ha,u⟩ := priceAt p s x
  obtain ⟨b,hb,v⟩ := priceAt p s y
  obtain ⟨c,hc,w⟩ := priceAt p s z
  apply le_trans (b:=B*inj3 (charge a) (charge b) (charge c))
  · unfold inj3
    simp only [mul_sum,mul_ite,mul_zero]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => sum_le_sum fun m _ => ?_
    split
    · exact le _ _ _ (by assumption) _ _ _ (u i) (v l) (w m)
    exact le_rfl
  rw [threeEq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (fee3 ⟨a,ha,le_rfl,le_rfl,le_rfl⟩ ⟨b,hb,le_rfl,le_rfl,le_rfl⟩
      ⟨c,hc,le_rfl,le_rfl,le_rfl⟩)) (by norm_num)) h

#print axioms oneLink
#print axioms twoLinks
#print axioms threeLinks
end

open Finset Contacts Cover Batch Paths Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
