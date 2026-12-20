import Uniform2754HighSourceOrderedEventOrdTransferProjection

/-! An exact chain edge reads only two visible rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

local instance : DecidableEq RequestRow := Classical.typeDecidableEq _

def twoDays (t : ℕ) (x y : RequestRow) :=
  pinSet t x.marks ∪ pinSet (t+1) y.marks

theorem day0 (t : ℕ) (x y : RequestRow) (i : Site) :
    (t,i) ∈ twoDays t x y ↔ i ∈ x.marks := by simp [twoDays,pinSet]

theorem day1 (t : ℕ) (x y : RequestRow) (i : Site) :
    (t+1,i) ∈ twoDays t x y ↔ i ∈ y.marks := by simp [twoDays,pinSet]

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)
  (t : ℕ) (x y : RequestRow)

theorem weight_eq (h : ∀ i, (t,i) ∈ P ↔ i ∈ x.marks) :
    localWeight b P E t x = localWeight b (twoDays t x y) E t x := by
  simp only [localWeight,PinFlow.marked,h,day0]

theorem routes_eq (h : ∀ i, (t,i) ∈ P ↔ i ∈ x.marks)
    (k : ∀ i, (t+1,i) ∈ P ↔ i ∈ y.marks) :
    routes R P t x = routes R (twoDays t x y) t x := by
  have eq (i c : Site) :
      takeChild R P t i c = takeChild R (twoDays t x y) t i c := by
    funext z
    simp only [takeChild,canonLeg,h,k,day0,day1]
  have ha (s : List (Site × Bool)) :
      enumerateRows R P t s = enumerateRows R (twoDays t x y) t s := by
    induction s with
    | nil => rfl
    | cons p s ih =>
      obtain ⟨i,r⟩ := p
      have ef : takeFork R P t i r = takeFork R (twoDays t x y) t i r := by
        funext z
        simp only [takeFork,eq]
      rw [enumerateRows,enumerateRows,ih,ef]
  exact ha _

def exactEdge : ℝ :=
  localWeight b (twoDays t x y) E t x * (copies (routes R (twoDays t x y) t x) y : ℝ)

theorem edge_eq (h : ∀ i, (t,i) ∈ P ↔ i ∈ x.marks)
    (k : ∀ i, (t+1,i) ∈ P ↔ i ∈ y.marks) :
    exactEdge R b E t x y = localWeight b P E t x * (copies (routes R P t x) y : ℝ) := by
  rw [weight_eq b P E t x y h,routes_eq R P t x y h k]
  rfl

theorem edge_nn (hb : ∀ t, 0 ≤ b t) (he : ∀ s i, 0 ≤ E s i) :
    0 ≤ exactEdge R b E t x y := by
  apply mul_nonneg _ (Nat.cast_nonneg _)
  refine mul_nonneg (prod_nonneg fun i _ => mul_nonneg (he _ _) ?_)
    (prod_nonneg fun _ _ => pow_nonneg (he _ _) _)
  unfold PinFlow.marked
  have := hb t
  positivity

#print axioms edge_eq
#print axioms edge_nn
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
