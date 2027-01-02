import Uniform2754HighSourceOrbitSeats
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false

section
set_option maxHeartbeats 2800000
section
set_option maxHeartbeats 3600000
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
structure Allocation (n m : ℕ) extends Stages k y n m where
  seat : Fin m → Seat k y n (m-1)

def admission (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket) :=
   ((Masks.ind (0<c)*routeCost k y (c-1) m v.same.plan b)*Masks.ind (Twin.centered p (Event.path k y) z)) +
   (routeCost k y c m v.absent.plan b*Masks.ind (¬Twin.centered p (Event.path k y) z) +
    ∑ j,occupied k y p c (v.used j) (v.seat j) b z)

theorem admissionBound (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Allocation k y n m) (b : Bucket n) :
    avg (admission k y p c v b) ≤ stageCost k i y c v.toStages b := by
  unfold admission stageCost
  rw [avgPlus,avgMultiple,centerMass h,avgPlus,avgMultiple,otherMass h,avgSeries,mul_sum]
  apply add_le_add
  · exact le_of_eq (by ring)
  apply add_le_add
  · exact le_of_eq (mul_comm _ _)
  exact sum_le_sum fun j _ => occupiedBound k i y p h c (v.used j) (v.seat j) b

def chosen (z : Ticket) (t : Fin 46) (out : Option Bool) :=
  match out with
  | none => z
  | some d => Twin.force t d z

theorem funded (p : Ticket → Path) (h : Seeded p (Event.path k y) (i+1))
    (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (f : Ticket → ℚ)
    (t : Fin 46) (out : Option Bool) (w : ℚ) (hw : 0≤w)
    (nn : ∀ z,0≤f z)
    (cover : ∀ z,f z ≤ w * admission k y p c v b z) :
    avg (fun z => f (chosen z t out)) ≤ 2 * (w * stageCost k i y c v.toStages b) := by
  have a := avgMono cover
  rw [avgMultiple] at a
  have q := a.trans (mul_le_mul_of_nonneg_left (admissionBound k i y p h c v b) hw)
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℚ)≤2))
  cases out with
  | some d => exact forceUpper t d f nn
  | none =>
    have d : 0≤avg f := div_nonneg (sum_nonneg fun z _ => nn z) (by positivity)
    change avg f ≤ 2 * avg f
    linarith only [d]
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

theorem assignedBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r : Bucket (n-3),relax k i y r →
      ∃ v : Allocation k y (n-3) (a+u.extra),∀ b ∈ group k i y (profile k i y r),
      ∃ p : Ticket → Path,Seeded p (Event.path k y) (i+1) ∧
      ∀ z,F z a d s e g j b ≤ (dated u a d * (C a d s e).w j)*admission k y p c v b z) :
    prefixBill k i y u (quote k i y n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply mixedBudget _ _ _ _ _ _ _ _ early x c nn
  intro a d h s e m g j live r hr
  obtain ⟨v,w⟩ := duty a d h s e m g j live r hr
  have rate := mul_nonneg (datedNN u a d) ((C a d s e).nn j)
  have q := mul_le_mul_of_nonneg_left (stageBound k i y early (profile k i y r) c v.toStages) rate
  unfold sectionCost at *
  rw [mul_sum,mul_sum] at q
  refine le_trans ?_ q
  apply sum_le_sum
  intro b hb
  obtain ⟨p,seed,price⟩ := w b hb
  have z := avgMono price
  rw [avgMultiple] at z
  exact z.trans (mul_le_mul_of_nonneg_left (admissionBound k i y p seed c v b) rate)

variable (t : Fin 46) (out : Shape → Option Bool)
def forceChoice (G : Ticket → Demands u C n) : Ticket → Demands u C n :=
   fun z a d s e g j b => G (chosen z t (out s)) a d s e g j b

theorem forceBudget (early : i<8) (x : Bucket 3) (G : Ticket → Demands u C n)
    (nn : ∀ z a d s e g j r,0 ≤ G z a d s e g j r)
    (p : ℕ → ℚ) (orig : prefixBill k i y u p C (blend k i y u C G) x) :
    prefixBill k i y u (fun m => 2*p m) C
      (blend k i y u C (forceChoice k i y u C t out G)) x := by
  intro a d h s e m g j l
  have q (r : Bucket n) : 0 ≤ blend k i y u C (forceChoice k i y u C t out G) a d s e g j r :=
    div_nonneg (sum_nonneg fun z _ => nn _ a d s e g j r) (by positivity)
  refine ⟨div_nonneg (sum_nonneg fun z _ => q z) (by positivity),?_⟩
  have r (b : Bucket n) : blend k i y u C (forceChoice k i y u C t out G) a d s e g j b ≤
      2*blend k i y u C G a d s e g j b := by
    unfold blend forceChoice
    cases out s with
    | some d' => exact forceUpper t d' (fun z => G z a d s e g j b) (fun z => nn z a d s e g j b)
    | none =>
      have z : 0 ≤ avg (fun w => G w a d s e g j b) :=
        div_nonneg (sum_nonneg fun w _ => nn w a d s e g j b) (by positivity)
      simp only [chosen]
      linarith only [z]
  have bound := avgMono r
  rw [avgMultiple] at bound
  have z := (orig a d h s e m g j l).2
  rw [markerRate k i early] at z ⊢
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (by positivity : 0≤((1:ℚ)/2048)^3)) (by positivity : 0≤(n.descFactorial 3:ℚ))) ?_
  linarith only [z]
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
