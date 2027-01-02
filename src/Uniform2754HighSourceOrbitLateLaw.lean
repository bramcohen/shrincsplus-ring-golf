import Uniform2754HighSourceOrbitAssignment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 3800000
set_option maxRecDepth 19000
section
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
