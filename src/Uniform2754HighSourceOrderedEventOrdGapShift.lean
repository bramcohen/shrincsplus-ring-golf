import Uniform2754HighSourceOrderedEventOrdGapAncestor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clipping and rescaling directed transition charges on a ring. -/
namespace Uniform2754.GapTransfer.Shift
noncomputable section
open Ancestor

structure Edge where
  leave : ℝ
  enter : ℝ
  scale : ℝ
  pos : 0 < scale

namespace Edge
variable (e : Edge)

def l := max 1 e.leave
def r := max 1 e.enter

def raw (a b : Bool) : ℝ :=
  if a then (if b then 1 else e.leave) else (if b then e.enter else 1)

/-- On a known occupied bond neither of the two absorbed change
factors was used. Both can be removed before summing that table. -/
def adjusted (a b : Bool) : ℝ :=
  if a then (if b then 1 / (e.l * e.r) else e.leave / e.l / e.scale)
  else (if b then e.enter / e.r * e.scale else 1)

theorem exact_edge (a b : Bool) :
    e.raw a b = pay a (e.l * e.scale) * pay b (e.r / e.scale) * e.adjusted a b := by
  have hl : 0 < e.l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr : 0 < e.r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs := e.pos
  cases a <;> cases b <;> simp [raw, adjusted, pay] <;> field_simp

theorem bond_le : e.adjusted true true ≤ 1 := by
  have h : (1:ℝ) ≤ e.l * e.r :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  simpa [adjusted] using one_div_le_one_div_of_le zero_lt_one h
end Edge

variable {ι : Type} [Fintype ι]

/-- The edge at i goes to σ i. Move the two charges onto their
respective occupied sites. The identity also holds for several cycles. -/
theorem cycle (σ : Equiv.Perm ι) (e : ι → Edge) (x : ι → Bool) (a : ι → ℝ) :
    (∏ i, pay (x i) (a i) * (e i).raw (x i) (x (σ i))) =
      ∏ i, pay (x i) (a i * ((e i).l * (e i).scale) *
          ((e (σ.symm i)).r / (e (σ.symm i)).scale)) *
        (e i).adjusted (x i) (x (σ i)) := by
  have factor (b : Bool) (s t : ℝ) : pay b (s*t) = pay b s * pay b t := by
    cases b <;> simp [pay]
  have reindex := Equiv.prod_comp σ (fun i =>
    pay (x i) ((e (σ.symm i)).r / (e (σ.symm i)).scale))
  simp only [Equiv.symm_apply_apply] at reindex
  simp only [Edge.exact_edge, factor, Finset.prod_mul_distrib, reindex]
  ring

#print axioms cycle
#print axioms Edge.bond_le
end
end Uniform2754.GapTransfer.Shift
