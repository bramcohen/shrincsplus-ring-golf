import Uniform2754HighSourceOrderedEventOrdTransferCut
import Uniform2754HighSourceOrderedEventOrdTransferPrices

/-! The residual on a cut is an actual forest coefficient. Only an
opening inequality and one-step inequalities are needed before the
terminal step, where all hidden copies vanish. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestMass ForestJoint PinFlow

def pureWord (U : Slice) : RequestRow := ⟨U,fun _ => 0⟩

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : Field)
  (C : RequestChain RequestRow) (f : ℕ → Slice)

def atCut (t : ℕ) (x : RequestRow) : ℝ :=
  if f t = x.marks then pending R b P E t x else 0

structure LocalCover : Prop where
  visible : ∀ x, C.visible x = x.marks
  support : ∀ p ∈ P, p.1 ≤ 45
  start : ForestJoint.joint R b P E 46 ≤ ∑ x ∈ C.states 10, C.initial x * atCut R b P E f 10 x
  step : ∀ t, 10 ≤ t → t ≤ 44 → ∀ x ∈ C.states t, f t = x.marks →
    pending R b P E t x ≤ ∑ y ∈ C.states (t+1), C.edge t x y * atCut R b P E f (t+1) y
  last : ∀ x ∈ C.states 44, pureWord (f 45) ∈ C.states 45 →
    C.edge 44 x (pureWord (f 45)) *
      (∏ y ∈ f 45, E 44 y * PinFlow.marked b P 45 y) ≤ C.finish x (f 45)

variable {R b P E C f} (D : LocalCover R b P E C f)
include D

theorem LocalCover.terminal_le (x : RequestRow) (hx : x ∈ C.states 44) :
    ∑ y ∈ C.states 45, C.edge 44 x y * atCut R b P E f 45 y ≤ C.finish x (f 45) := by
  have zero (y : RequestRow) (hy : y ≠ pureWord (f 45)) :
      C.edge 44 x y * atCut R b P E f 45 y = 0 := by
    rw [atCut]
    split
    next hv =>
      have hh : y.hidden ≠ (fun _ => 0) := by
        intro he
        apply hy
        cases y
        exact congrArg₂ RequestRow.mk hv.symm he
      rw [terminal R b P E y D.support, if_neg hh, mul_zero]
    · exact mul_zero _
  by_cases h : pureWord (f 45) ∈ C.states 45
  · rw [sum_eq_single_of_mem _ h (fun y _ hy => zero y hy)]
    rw [atCut, if_pos (show f 45 = (pureWord (f 45)).marks from rfl),
        terminal R b P E _ D.support,
        if_pos (show (pureWord (f 45)).hidden = (fun _ => 0) from rfl)]
    exact D.last x hx h
  · rw [sum_eq_zero (fun y hy => zero y (by rintro rfl; exact h hy))]
    exact C.finish_nn _ _

theorem LocalCover.bound :
    ForestJoint.joint R b P E 46 ≤ C.mass 34 f := by
  have aux (n t : ℕ) (ht : 10 ≤ t) (he : t+n = 44) (x : RequestRow) (hx : x ∈ C.states t) :
      atCut R b P E f t x ≤ C.follow f n t x := by
    induction n generalizing t x with
    | zero =>
      have h : t = 44 := by omega
      subst t
      rw [atCut,RequestChain.follow,D.visible]
      split
      next hv => exact (D.step 44 (by decide) le_rfl x hx hv).trans (D.terminal_le x hx)
      · exact le_rfl
    | succ n ih =>
      rw [atCut,RequestChain.follow,D.visible]
      split
      next hv =>
        refine (D.step t ht (by omega) x hx hv).trans (sum_le_sum fun y hy => ?_)
        exact mul_le_mul_of_nonneg_left (ih _ (by omega) (by omega) y hy) (C.edge_nn _ _ _)
      · exact le_rfl
  exact D.start.trans (sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (aux 34 10 le_rfl rfl x hx) (C.initial_nn x))

#print axioms LocalCover.bound
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
