import Uniform2754HighSourceOrbitAssignment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
