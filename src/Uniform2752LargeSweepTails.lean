import Uniform2752LargeSweepDonor

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
variable [DecidableEq X]

def distinct (f : Y → Option X) : Prop :=
  ∀ y z x, f y = some x → f z = some x → y = z

open scoped Classical in
def tails (f : Y → Option X) : Finset X :=
  univ.filter fun x => ∃ y, f y = some x

omit [DecidableEq Y] in
theorem tails_prod (a : X → ℚ) (f : Y → Option X) (d : distinct f) :
    ∏ x ∈ tails f, a x = ∏ y, factor a (f y) := by
  classical
  have use (x : X) (h : x ∈ tails f) : ∃ y, f y = some x := (mem_filter.mp h).2
  let pick (x : X) (h : x ∈ tails f) := (use x h).choose
  have src (x : X) (h : x ∈ tails f) : f (pick x h) = some x := (use x h).choose_spec
  let U := univ.filter fun y => f y ≠ none
  have full : ∏ y ∈ U, factor a (f y) = ∏ y, factor a (f y) := by
    apply prod_subset (subset_univ U)
    intro y _ hy
    have z : f y = none := by simpa [U] using hy
    rw [z]
    rfl
  rw [← full]
  refine prod_bij pick ?_ ?_ ?_ ?_
  · intro x hx
    simp [U,src x hx]
  · intro x hx z hz eq
    exact Option.some.inj ((src x hx).symm.trans ((congrArg f eq).trans (src z hz)))
  · intro y hy
    cases eq : f y with
    | none => exact False.elim ((mem_filter.mp hy).2 eq)
    | some x =>
      have hx : x ∈ tails f := mem_filter.mpr ⟨mem_univ _,y,eq⟩
      exact ⟨x,hx,d _ _ x (src x hx) eq⟩
  · intro x hx
    rw [src x hx]
    rfl

/-- Eliminate a source whose price depends only on its selected set.
The distinctness requirement holds on S and is dropped only after pricing. -/
theorem eliminate_selected (S : Finset (Y → Option X)) (base : Y → ℚ)
    (edge : X → Y → ℚ) (a : X → ℚ) (H : ℚ) (acquire : Finset X → ℚ)
    (hb : ∀ y, 0 ≤ base y) (hd : ∀ x y, 0 ≤ edge x y)
    (ha : ∀ x, 0 ≤ a x) (hh : 0 ≤ H)
    (matching : ∀ f ∈ S, distinct f)
    (select : ∀ J, acquire J ≤ H * ∏ x ∈ J, a x) :
    ∑ f ∈ S, acquire (tails f) * ∏ y, choice base edge y (f y) ≤
      H * ∏ y, (base y + ∑ x, a x * edge x y) := by
  refine eliminate S base edge a H (fun f => acquire (tails f)) hb hd ha hh ?_
  intro f hf
  rw [← tails_prod a f (matching f hf)]
  exact select _

#print axioms eliminate_selected
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
