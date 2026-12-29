import Uniform2752InteriorBandInitial

/-! From local response checks to the value numerator. The
terminal and transition costs here are in numerator units. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Inputs where
  den : ℕ
  front : ℕ
  T0 : Vec
  T4 : Vec
  blocks : List BlockIn
  initial : List ℕ

namespace Inputs
variable (p : Inputs)

def exactValue := ratValue p.den p.front p.T0 p.T4 p.blocks p.initial
def roundedValue := value p.den p.front p.T0 p.T4 p.blocks p.initial
def outputVec := outVec p.den p.front p.T0 p.T4 p.blocks

theorem rounded {x : ℕ}
    (recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial)
    (eval : p.roundedValue = some x) : p.exactValue ≤ x := by
  obtain ⟨a,eq,bound⟩ := recur
  have e : a = x := Option.some.inj (eq.symm.trans eval)
  subst x
  exact bound

end Inputs

structure Program (X : Type) where
  w : ℕ → X → X → ℚ
  mark : ℕ → X → X → Prop
  guard : X → ℚ
  init : X → ℚ
  count : X → ℕ

namespace Program
variable {X J : Type} [Fintype X] [Fintype J] (p : Program X) (inputs : Inputs)

def amount (n : ℕ) :=
  ∑ s, p.init s * InteriorFoldRecur.markSum p.w p.mark p.guard 0 n s

structure Checked (J : Type) [Fintype J] (v e : ℕ → X → ℚ) : Prop where
  w0 : ∀ L s x, L < inputs.blocks.length → 0 ≤ p.w L s x
  init0 : ∀ s, 0 ≤ p.init s
  terminal : ∀ s, p.guard s ≤ v inputs.blocks.length s
  zero : ∀ s, 0 ≤ e inputs.blocks.length s
  rows : ∀ L, L < inputs.blocks.length → ∀ s, ∃ a : Row X J,
    a.Check (p.w L s) (p.mark L s) (v (L+1)) (e (L+1)) (v L s) (e L s)
  support : ∀ s, p.init s ≠ 0 → p.count s < inputs.initial.length
  entry : ∀ c ∈ range inputs.initial.length,
    ∑ s with p.count s = c, p.init s * e 0 s ≤
      (inputs.initial.getD c 0 : ℚ) * (qat inputs.outputVec c).2

variable {p inputs} {v e : ℕ → X → ℚ}

theorem Checked.exact_bound (h : p.Checked inputs J v e) :
    p.amount inputs.blocks.length ≤ inputs.exactValue :=
  (Row.marked_bound p.w p.mark p.guard _ v e h.w0 h.terminal h.zero h.rows p.init h.init0).trans
    (initial_bound _ _ _ _ _ h.support h.entry)

theorem Checked.value_bound (h : p.Checked inputs J v e) {x : ℕ}
    (recur : RecurTarget inputs.den inputs.front inputs.T0 inputs.T4 inputs.blocks inputs.initial)
    (eval : inputs.roundedValue = some x) : p.amount inputs.blocks.length ≤ x :=
  h.exact_bound.trans (inputs.rounded recur eval)

#print axioms Checked.value_bound
end Program
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
