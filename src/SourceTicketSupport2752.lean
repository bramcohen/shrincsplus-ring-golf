import Uniform2754ChainRimStack
/-! SourceLean2752.md. The actual installed natural rows have triangular support. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option autoImplicit false

namespace MenuDP
def Triangular (x : Tickets) : Prop := ∀ n s j, n < s ∨ n < j → x n s j = 0

namespace Triangular
variable {x y : Tickets}

theorem empty : Triangular 0 := fun _ _ _ _ => rfl

theorem start : Triangular oneTicket := by
  intro n s j out
  unfold oneTicket
  exact if_neg (by omega)

theorem plus (a : Triangular x) (b : Triangular y) : Triangular (x+y) := by
  intro n s j out
  simp only [Pi.add_apply,a n s j out,b n s j out,zero_add]

theorem scale (c : ℕ) (a : Triangular x) : Triangular (chargeN c x) := by
  intro n s j out
  simp only [chargeN,a n s j out,mul_zero]

theorem total {I : Type} (U : Finset I) {f : I → Tickets}
    (a : ∀ i ∈ U, Triangular (f i)) : Triangular (∑ i ∈ U, f i) := by
  intro n s j out
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => a i hi n s j out)

theorem advance (v : ℕ → Ticket) (a : Triangular x) : Triangular (push v x) := by
  intro n s j out
  cases n with
  | zero => rfl
  | succ n =>
    simp only [push,a n s j (by omega),a n s (j-1) (by omega),
      a n (s-1) j (by omega),a n (s-1) (j-1) (by omega),mul_zero,ite_self,zero_add]

theorem iterate (V : NOp) (hv : ∀ z, Triangular z → Triangular (V z))
    (a : Triangular x) (m : ℕ) : Triangular (many V x m) := by
  induction m with
  | zero => exact a
  | succ m ih => exact hv _ ih

theorem cooked (R : Recipe) (V : ℕ → NOp)
    (hv : ∀ i z, Triangular z → Triangular (V i z)) (a : Triangular x)
    (fuel h k : ℕ) : Triangular (cook R V x fuel h k) := by
  induction fuel generalizing h k with
  | zero => exact a
  | succ n ih =>
    rw [cook]
    split
    · exact a
    cases R.quote h k with
    | stop => exact a
    | draw =>
      apply total
      intro i _
      exact scale _ (hv i _ (ih h (k-i)))
    | split c =>
      by_cases ok : k ≤ c*h
      · simp only [if_pos ok]
        apply total
        intro m _
        apply scale
        apply iterate _ (hv h)
        split
        · exact a
        · exact ih _ _
      · simp only [if_neg ok]
        exact a

theorem layer (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → NOp)
    (hv : ∀ C z, Triangular z → Triangular (V C z)) (a : Triangular x)
    (l : List (Fin 4)) : Triangular (iLayer J due rule n M V x l) := by
  induction l with
  | nil => exact a
  | cons i l ih =>
    rw [iLayer]
    apply cooked _ _ _ ih
    exact fun _ => hv _

theorem early (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) (z : Tickets)
    (a : Triangular z) : Triangular (earlyI q big C z) := by
  unfold earlyI
  split
  · exact advance _ a
  · exact empty

theorem late (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) (z : Tickets)
    (a : Triangular z) : Triangular (lateI q big C z) := by
  unfold lateI
  split
  · exact advance _ a
  · exact empty

theorem initial (q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :
    Triangular (initialFees q d m big far k) := by
  have stack : Triangular (stackFees q d m big) := by
    unfold stackFees
    exact layer _ _ _ _ _ _ (early q big) start _
  unfold initialFees
  dsimp only
  split
  · apply scale
    apply advance
    exact cooked _ _ (fun _ _ => advance _) stack _ _ _
  · exact cooked _ _ (fun _ _ => advance _) stack _ _ _

theorem front (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :
    Triangular (initialRows q d count m big) := by
  unfold initialRows
  exact plus (initial q d m big false _) (initial q d m big true _)

theorem rear (q h : ℕ) (v : Mask) (big : Bool) :
    Triangular (finalRows q h v big) := by
  unfold finalRows
  dsimp only
  cases Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | none => exact layer _ _ _ _ _ _ (late q big) start _
  | some i =>
    by_cases z : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
    · simp only [if_pos z]
      exact cooked _ _ (fun _ => late q big _) start _ _ _
    · simp only [if_neg z]
      exact layer _ _ _ _ _ _ (late q big) start _

#print axioms empty
#print axioms plus
#print axioms scale
#print axioms total
#print axioms iterate
#print axioms early
#print axioms late
#print axioms initial
#print axioms start
#print axioms advance
#print axioms cooked
#print axioms layer
#print axioms front
#print axioms rear
end Triangular
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
