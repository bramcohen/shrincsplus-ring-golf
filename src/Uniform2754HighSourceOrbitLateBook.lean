import Uniform2754HighSourceOrbitLateSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false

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
#print axioms lateAssemble
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
