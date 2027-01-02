import Uniform2754HighSourceOrbitLateLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

section
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
section
open Finset Contacts Batch
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
section
variable {I : Type} [Fintype I] [DecidableEq I] (p : I → Ticket → Path) (H : I → Ticket → Prop)
abbrev LateSlot := {v : Slot // 19≤v.t ∧ v.t≤44}
def chargeLate (T : Finset I) (v : I → LateSlot) (i : I) (x : Ticket) :=
    if i∈T then Masks.ind (H i x ∧ (p i x).site (v i).val.t=(v i).val.u)
    else Masks.ind (H i x)

def poolMask (b : I → Ticket) := ∏ i,Masks.ind (H i (b i))

theorem fixedLate (T : Finset I) (v : I → LateSlot) (ok : ∀ i ∈ T,LateLaw (p i) (H i)) :
    (∑ b : I → Ticket,∏ i,chargeLate p H T v i (b i)) ≤
    (1/2048:ℚ)^T.card * ∑ b,poolMask H b := by
  unfold poolMask
  rw [←Fintype.prod_sum (chargeLate p H T v),←Fintype.prod_sum (fun i x => Masks.ind (H i x))]
  let r := fun i => if i∈T then (1/2048:ℚ) else 1
  have rate : ∏ i,r i=(1/2048:ℚ)^T.card := by
    unfold r
    rw [←prod_filter]
    simp
  rw [←rate,←prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    apply sum_nonneg
    intro x _
    unfold chargeLate
    split <;> exact indPos _
  intro i _
  by_cases m : i∈T
  · simp only [r,chargeLate,if_pos m]
    exact ok i m (v i).val (v i).property.1 (v i).property.2
  simp [r,m,chargeLate]

abbrev LatePlan (I : Type) (d : ℕ) := Finset I → Fin d.factorial → I → LateSlot
def lateSum (pool : Finset I) (d : ℕ) (v : LatePlan I d) (b : I → Ticket) :=
  ∑ T ∈ pool.powersetCard d,∑ l : Fin d.factorial,∏ i,chargeLate p H T (v T l) i (b i)

theorem lateBound (pool : Finset I) (d : ℕ) (v : LatePlan I d)
    (ok : ∀ i ∈ pool,LateLaw (p i) (H i)) (u : Joint.Query) (a : ℕ)
    (size : pool.card=u.total-a) :
    (∑ b,lateSum p H pool d v b) ≤ dated u a d * ∑ b,poolMask H b := by
  unfold lateSum
  rw [sum_comm]
  refine le_trans (b:=∑ _ ∈ pool.powersetCard d,∑ _ : Fin d.factorial,
    (1/2048:ℚ)^d * ∑ b,poolMask H b) ?_ ?_
  · apply sum_le_sum
    intro T h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    rw [sum_comm]
    apply sum_le_sum
    intro l _
    have e := fixedLate p H T (v T l) (fun i m => ok i (sub m))
    rwa [sz] at e
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_powersetCard,card_univ,
    Fintype.card_fin,size,dated,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_pow,
    one_pow]
  exact le_of_eq (by ring)
end

variable {n : ℕ}

abbrev Labels (n : ℕ) := Option (Fin n)
def pairDraw (n : ℕ) : (Labels n → Ticket) ≃ Bucket n × Ticket where
  toFun x := (fun j => x (some j),x none)
  invFun b a := a.elim b.2 b.1
  left_inv x := by funext a;cases a <;> rfl
  right_inv x := by rfl

structure LateLine (n d available : ℕ) where
  p : Labels n → Ticket → Path
  H : Labels n → Ticket → Prop
  pool : Finset (Labels n)
  law : ∀ j ∈ pool,LateLaw (p j) (H j)
  size : pool.card=available
  plan : LatePlan (Labels n) d

variable (u : Joint.Query) (a d : ℕ)
structure Split (n : ℕ) (u : Joint.Query) (a d : ℕ) where
  count : ℕ
  lines : Fin count → LateLine n d (u.total-a)

variable (S : Split n u a d)
def withLate (x : Labels n → Ticket) :=
  ∑ j,lateSum (S.lines j).p (S.lines j).H (S.lines j).pool d (S.lines j).plan x
def beforeLate (x : Labels n → Ticket) :=
  ∑ j,poolMask (S.lines j).H x

theorem splitBound :
    ∑ x,withLate u a d S x ≤ dated u a d * ∑ x,beforeLate u a d S x := by
  unfold withLate beforeLate
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x j => poolMask (S.lines j).H x),mul_sum]
  exact sum_le_sum fun j _ => lateBound _ _ _ d _ (S.lines j).law u a (S.lines j).size

def onSection (D : Finset (Bucket n)) (F : Bucket n → Ticket → ℚ) (x : Labels n → Ticket) :=
  if (pairDraw n x).1 ∈ D then F (pairDraw n x).1 (pairDraw n x).2 else 0

theorem onSectionSum (D : Finset (Bucket n)) (F : Bucket n → Ticket → ℚ) :
    (∑ x,onSection D F x)/Fintype.card Ticket = ∑ b ∈ D,avg (F b) := by
  have eq := Equiv.sum_comp (pairDraw n) (fun q => if q.1 ∈ D then F q.1 q.2 else 0)
  unfold onSection avg
  rw [eq,Fintype.sum_prod_type,←sum_div]
  apply congrArg (fun q : ℚ => q/(Fintype.card Ticket:ℚ))
  rw [←sum_subset (subset_univ D) (f:=fun b => ∑ z,if b ∈ D then F b z else 0)
    (by intro b _ h;simp only [if_neg h,sum_const_zero])]
  exact sum_congr rfl fun b h => sum_congr rfl fun z _ => if_pos h

theorem splitSection (D : Finset (Bucket n)) (F G : Bucket n → Ticket → ℚ)
    (w : ℚ) (pos : 0≤w)
    (after : ∀ x,onSection D F x ≤ w * withLate u a d S x)
    (before : ∀ x,beforeLate u a d S x ≤ onSection D G x) :
    (∑ b ∈ D,avg (F b)) ≤ (dated u a d*w)*∑ b ∈ D,avg (G b) := by
  rw [←onSectionSum,←onSectionSum,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have r := sum_le_sum (s:=univ) (fun x _ => after x)
  have q := sum_le_sum (s:=univ) (fun x _ => before x)
  rw [←mul_sum] at r
  rw [mul_comm (dated u a d),mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left
    ((splitBound u a d S).trans (mul_le_mul_of_nonneg_left q (datedNN u a d))) pos)
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

theorem splitBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r : Bucket (n-3),relax k i y r →
      ∃ v : Allocation k y (n-3) (a+u.extra),
      ∃ p : Ticket → Path,Seeded p (Event.path k y) (i+1) ∧
      ∃ S : Split (n-3) u a d,
      (∀ q,onSection (group k i y (profile k i y r)) (fun b z => F z a d s e g j b) q ≤
        (C a d s e).w j * withLate u a d S q) ∧
      ∀ q,beforeLate u a d S q ≤ onSection (group k i y (profile k i y r)) (admission k y p c v) q) :
    prefixBill k i y u (quote k i y n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply mixedBudget _ _ _ _ _ _ _ _ early x c nn
  intro a d h s e m g j live r hr
  obtain ⟨v,p,seed,S,after,before⟩ := duty a d h s e m g j live r hr
  have rate := mul_nonneg (datedNN u a d) ((C a d s e).nn j)
  have q := mul_le_mul_of_nonneg_left (stageBound k i y early (profile k i y r) c v.toStages) rate
  unfold sectionCost at *
  rw [mul_sum,mul_sum] at q
  refine le_trans ?_ q
  refine le_trans (splitSection u a d S _ _ _ _ ((C a d s e).nn j) after before) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  exact mul_le_mul_of_nonneg_left (admissionBound k i y p seed c v b) rate

structure LateBook (n : ℕ) where
  c : ℕ
  t : Fin 46
  out : Shape → Option Bool
  u : Joint.Query
  age : u.floorAge = floor k i
  C : Programs (firstFrame k y i) k (i+1) u
  init : ∀ a d s e,(C a d s e).P=tight s (firstFrame k y i) k (i+1)
  F : Bucket 3 → Ticket → Demands u C (n-3)
  nn : ∀ x z a d s e g j r,0 ≤ F x z a d s e g j r
  duty : ∀ x a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r : Bucket (n-3),relax k i y r →
      ∃ v : Allocation k y (n-3) (a+u.extra),
      ∃ p : Ticket → Path,Seeded p (Event.path k y) (i+1) ∧
      ∃ S : Split (n-3) u a d,
      (∀ q,onSection (group k i y (profile k i y r)) (fun b z => F x z a d s e g j b) q ≤
        (C a d s e).w j * withLate u a d S q) ∧
      ∀ q,beforeLate u a d S q ≤ onSection (group k i y (profile k i y r)) (admission k y p c v) q
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e

section
variable (W : LateBook k i y n)
def lateChoice (x : Bucket 3) : Ticket → Demands W.u W.C n :=
  forceChoice k i y W.u W.C W.t W.out (remainderBill (n:=n) k i y W.u W.C (W.F x))

def latePackage (early : i<8) : Part k i y n where
  u := W.u
  age := W.age
  p := fun m => 2 * quote k i y n W.c m
  nn := fun a => mul_nonneg (by norm_num) (priceNonneg k i y n W.c a)
  C := W.C
  init := W.init
  D := fun x _ => blend k i y W.u W.C (lateChoice k i y W x)
  budget := by
    intro x _
    apply forceBudget
    · exact early
    · intro z a d s e g j r
      exact mul_nonneg (indPos _) (W.nn x z a d s e g j _)
    exact splitBudget k i y W.u W.C (W.F x) early x W.c (W.nn x) (W.duty x)
  grid := W.grid
  nextStep := W.nextStep
end
variable (hn : 3≤n) (hi : i<44)
def signedRoutes (W : LateBook k i y n) (x : Bucket 3) (v : Bool) : Ticket → Demands W.u W.C (n-3) :=
  bookedSide (x 2) k i hi y W.u W.C (forceChoice k i y W.u W.C W.t W.out (W.F x)) v

variable {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)

def lateSupply := ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
    ∃ F : J → Parts,
      detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤
        ∑ j,partialSum k i y (latePackage k i y (W j) early) (F j) ∧
      ∀ j,availableRoutes s k y i (W j).u (W j).C (signedRoutes k i y hi (W j) x v z) x (orbitLeftover b) (F j)

def lateAssemble (routes : lateSupply k i y hn hi W early) :
    Twin.Producer k i hn hi y (fun j => latePackage k i y (W j) early) where
  fees := fun j x v => bookedSide (x 2) k i hi y (W j).u (W j).C (lateChoice k i y (W j) x) v
  nn := by
    intro j x v z a d s e g l b
    exact mul_nonneg (indPos _) ((W j).nn x _ a d s e g l (orbitLeftover b))
  weight := fun j x => paired (x 2) k i hi y (W j).u (W j).C (lateChoice k i y (W j) x)
  supply := by
    intro x s b v z h
    obtain ⟨F,p,q⟩ := routes x s b v z h
    refine ⟨F,p,?_⟩
    intro j
    exact (activeBill k i hn hi y early s x b v z h (W j).u (W j).C
      (signedRoutes k i y hi (W j) x v) (F j)).mpr (q j)
end

abbrev OrderTag (n m : ℕ) := Finset (Fin n) × Fin m.factorial
abbrev Voucher (n m : ℕ) := OrderTag n m ⊕ OrderTag n m ⊕ (Fin m × OrderTag n (m-1))
variable {n m : ℕ} (k : Fin 3) (y : Ticket)
def credit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) (u : OrderTag n m) :=
  if u.1∈((survivors (survivor k y) b)ᶜ).powersetCard m then
    Masks.ind ((survivors (survivor k y) b).card=c)* (F u *
      ∏ j ∈ u.1,Masks.ind ((v.plan u.1 u.2 j).hit k (b j)))
  else 0

theorem creditSum (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) :
    (∑ u,credit k y c v b F u) =
    Masks.ind ((survivors (survivor k y) b).card=c)*
      ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
        ∑ l : Fin m.factorial,F (T,l)* ∏ j ∈ T,Masks.ind ((v.plan T l j).hit k (b j)) := by
  rw [Fintype.sum_prod_type,mul_sum]
  let D := ((survivors (survivor k y) b)ᶜ).powersetCard m
  rw [←sum_subset (subset_univ D) (f:=fun T => ∑ l,credit k y c v b F (T,l))
    (by intro T _ h;unfold D at h;simp [credit,h])]
  apply sum_congr rfl
  intro T h
  unfold D at h
  simp only [credit,h,if_true,mul_sum]

theorem flatCredit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (w : ℚ) :
    (∑ u,credit k y c v b (fun _ => w) u)=routeCost k y c m v.plan b*w := by
  rw [creditSum,routeCost]
  simp only [←mul_sum]
  ring

variable (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket)
def stamp : Voucher n m → ℚ
  | .inl u => credit k y (c-1) v.same b
      (fun _ => Masks.ind (0<c)*Masks.ind (Twin.centered p (Event.path k y) z)) u
  | .inr (.inl u) => credit k y c v.absent b
      (fun _ => Masks.ind (¬Twin.centered p (Event.path k y) z)) u
  | .inr (.inr (j,u)) => credit k y c (v.used j) b
      (fun r => Masks.ind (¬Twin.centered p (Event.path k y) z ∧
        (p z).site (v.seat j r.1 r.2).val.t=(v.seat j r.1 r.2).val.u)) u

theorem stampSum : (∑ u,stamp k y p c v b z u)=admission k y p c v b z := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [stamp]
  rw [flatCredit,flatCredit,Fintype.sum_prod_type]
  simp only [creditSum,admission,occupied]
  ring

theorem stampPos (u : Voucher n m) : 0 ≤ stamp k y p c v b z u := by
  rcases u with u|u|⟨j,u⟩ <;> simp only [stamp,credit] <;> split
  all_goals first | exact le_rfl | apply mul_nonneg (indPos _);apply mul_nonneg
  all_goals first | exact indPos _ | exact mul_nonneg (indPos _) (indPos _) |
    exact prod_nonneg fun _ _ => indPos _
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
