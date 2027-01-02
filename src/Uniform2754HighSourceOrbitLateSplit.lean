import Uniform2754HighSourceOrbitAssignment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 3800000
set_option maxRecDepth 19000
section
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
section
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)

theorem priceNonneg (n c m : ℕ) : 0≤quote k i y n c m := by
  have price (x : Ticket) : 0≤charge k i y (units k y) x := by
    unfold charge silentFee
    apply add_nonneg
    · split
      · exact div_nonneg (by norm_num) (probNN _)
      exact le_rfl
    split <;> positivity
  have weighted (b : Bucket (n-3)) (r j : ℕ) :
      0 ≤ weightedCount (survivor k y) (charge k i y (units k y)) r j b :=
    mul_nonneg (mul_nonneg (indPos _) (by positivity))
      (sum_nonneg fun T _ => prod_nonneg fun a _ => price (b a))
  rw [quote,←mixedInvoice]
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro b _
  have w := otherNN (i+1)
  have h : 0 ≤ chance (i+1) := by unfold chance;positivity
  apply mul_nonneg (indPos _)
  unfold mixedCount merged
  exact add_nonneg (mul_nonneg (mul_nonneg (indPos _) h) (weighted b _ _))
    (add_nonneg (mul_nonneg w (weighted b _ _)) (mul_nonneg (by positivity) (weighted b _ _)))

structure Workbook (n : ℕ) where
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
      ∃ v : Allocation k y (n-3) (a+u.extra),∀ b ∈ group k i y (profile k i y r),
      ∃ p : Ticket → Path,Seeded p (Event.path k y) (i+1) ∧
      ∀ z,F x z a d s e g j b ≤ (dated u a d * (C a d s e).w j)*admission k y p c v b z
  grid : Joint.Grid
  nextStep : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted grid u.grant a d e

variable (W : Workbook k i y n)
def afterChoice (x : Bucket 3) : Ticket → Demands W.u W.C n :=
  forceChoice k i y W.u W.C W.t W.out (remainderBill (n:=n) k i y W.u W.C (W.F x))

def package (early : i<8) : Part k i y n where
  u := W.u
  age := W.age
  p := fun m => 2 * quote k i y n W.c m
  nn := fun a => mul_nonneg (by norm_num) (priceNonneg k i y n W.c a)
  C := W.C
  init := W.init
  D := fun x _ => blend k i y W.u W.C (afterChoice k i y W x)
  budget := by
    intro x _
    apply forceBudget
    · exact early
    · intro z a d s e g j r
      exact mul_nonneg (indPos _) (W.nn x z a d s e g j _)
    exact assignedBudget k i y W.u W.C (W.F x) early x W.c (W.nn x) (W.duty x)
  grid := W.grid
  nextStep := W.nextStep
#print axioms package
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)

def actual (W : Workbook k i y n) (x : Bucket 3) (v : Bool) : Ticket → Demands W.u W.C (n-3) :=
  bookedSide (x 2) k i hi y W.u W.C (forceChoice k i y W.u W.C W.t W.out (W.F x)) v

variable {J : Type} [Fintype J] (W : J → Workbook k i y n) (early : i<8)

def supply := ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
    ∃ F : J → Parts,
      detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤
        ∑ j,partialSum k i y (package k i y (W j) early) (F j) ∧
      ∀ j,availableRoutes s k y i (W j).u (W j).C (actual k i hi y (W j) x v z) x (orbitLeftover b) (F j)

def assemble (routes : supply k i hn hi y W early) :
    Twin.Producer k i hn hi y (fun j => package k i y (W j) early) where
  fees := fun j x v => bookedSide (x 2) k i hi y (W j).u (W j).C (afterChoice k i y (W j) x) v
  nn := by
    intro j x v z a d s e g l b
    exact mul_nonneg (indPos _) ((W j).nn x _ a d s e g l (orbitLeftover b))
  weight := fun j x => paired (x 2) k i hi y (W j).u (W j).C (afterChoice k i y (W j) x)
  supply := by
    intro x s b v z h
    obtain ⟨F,p,q⟩ := routes x s b v z h
    refine ⟨F,p,?_⟩
    intro j
    exact (activeBill k i hn hi y early s x b v z h (W j).u (W j).C
      (actual k i hi y (W j) x v) (F j)).mpr (q j)
#print axioms assemble
end

section
section
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
def LateLaw (p : Ticket → Path) (H : Ticket → Prop) :=
    ∀ v : Slot,19≤v.t → v.t≤44 →
    (∑ x,Masks.ind (H x ∧ (p x).site v.t=v.u)) ≤ (1/2048:ℚ)*∑ x,Masks.ind (H x)
def holdsAfter (H : Ticket → Prop) :=
    ∀ x a (b : Bits 11),8≤a → a+11≤44 → H x → H (Wide.replace x a b)

private theorem normCount {A : Type} [Fintype A] (P : A → Prop) [s : DecidablePred P] :
    (∑ x,Masks.ind (P x)) = ((univ.filter P).card:ℚ) := by
  have raw (Q : A → Prop) : (∑ x,Masks.ind (Q x)) = ((univ.filter Q).card:ℚ) := by
    simp [Masks.ind]
  rw [Subsingleton.elim s (Classical.decPred P)]
  exact raw P

theorem latePath (p : Ticket → Path) (H : Ticket → Prop) (ok : holdsAfter H)
    (unchanged : ∀ a,8≤a → a+11≤44 → ∀ x (b : Bits 11),(p (Wide.replace x a b)).site a=(p x).site a)
    (free : ∀ a,8≤a → a+11≤44 → ∀ x, read (p x) a 11=read (Event.path 0 x) a 11) :
    LateLaw p H := by
  intro v lo hi
  have l : 8≤v.t-11 := by omega
  have d : v.t-11+11=v.t := Nat.sub_add_cancel (by omega)
  have z : v.t-11+11≤44 := by omega
  have e := pathCount p (unchanged _ l z) (free _ l z) (by omega) le_rfl v.u H
    (fun x b => ok x _ b l z)
  rw [d] at e
  have cast (a b : ℕ) (m : a*2^11≤b) : (a:ℚ) ≤ (1/2048:ℚ)*b := by
    have q : (a:ℚ)*2^11≤b := by exact_mod_cast m
    linarith
  rw [normCount,normCount]
  exact cast _ _ e

theorem lateOrdinary (k : Fin 3) (i : ℕ) (y : Ticket) (early : i<8) (key : Key i) :
    LateLaw (Event.path k) (fun x => signature k i y x=key ∧ ¬survivor k y x) := by
  apply latePath
  · rintro x a b lo hi ⟨p,q⟩
    refine ⟨Eq.trans ?_ p,?_⟩
    · funext t
      have u : t.val<8 := by omega
      have s := beforeSibling k x (z:=a) b u (by omega : t.val<a)
      have d : Event.digits (Wide.replace x a b)=Event.digits x := by unfold Event.digits;rw [Wide.ranks]
      have v : (Event.path k (Wide.replace x a b)).site (t.val+1)=(Event.path k x).site (t.val+1) :=
        Wide.start _ _ _ _ (by omega) (by omega)
      unfold signature PriorMask.signature
      split
      next e => simp only [Prod.mk.injEq,decide_eq_decide];simpa [←e,send,v,s,d]
      simp only [Prod.mk.injEq,decide_eq_decide];simp [childHit,send,v,s,d]
    unfold survivor
    rw [Wide.start k x a b lo (by decide)]
    exact q
  · intro a _ hi x b
    exact Wide.start k x a b le_rfl (by omega)
  intro a _ _ x
  rfl

theorem lateArtificial {p : Ticket → Path} {w : Path} {t : ℕ} (h : Seeded p w t) :
    LateLaw p (fun x => ¬Twin.centered p w x) := by
  have u := h.early
  apply latePath
  · intro x a b lo hi
    simp only [Twin.centered]
    rw [Twin.start h u lo (by omega)]
    exact id
  · intro a l z
    exact Twin.start h (by omega) le_rfl (by omega)
  intro a l z
  exact suffixRead h (by omega) (by omega)
#print axioms lateOrdinary
#print axioms lateArtificial
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
#print axioms lateBound
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
#print axioms splitSection
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
