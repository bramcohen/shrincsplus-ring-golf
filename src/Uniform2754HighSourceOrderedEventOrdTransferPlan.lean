import Uniform2754HighSourceOrderedEventOrdTransferSupply

/-! Integrate tests over the independent nonempty decisions of
each hidden slot and the optional decisions of each root or mark.
A separable test factors by site even for an interleaved slot list. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def choices (r : Bool) : List (Totals → Totals) :=
  if r then [sendLeft,sendRight,sendBoth] else [id,sendLeft,sendRight,sendBoth]

def actions (r : Bool) (g : Totals → ℕ) (p : Totals) :=
  ((choices r).map fun a => g (a p)).sum

variable {ι : Type} [DecidableEq ι]

abbrev Plan (ι : Type) := ι → Totals

def changeAt (i : ι) (a : Totals → Totals) (x : Plan ι) :=
  Function.update x i (a (x i))

def extendPlan (i : ι) (r : Bool) (f : Plan ι → ℕ) (x : Plan ι) :=
  ((choices r).map fun a => f (changeAt i a x)).sum

def integrate : List (ι × Bool) → (Plan ι → ℕ) → ℕ
  | [], f => f (fun _ => (0,0))
  | (i,r)::s, f => integrate s (extendPlan i r f)

def localsAt (i : ι) : List (ι × Bool) → (Totals → ℕ) → ℕ
  | [], g => g (0,0)
  | (j,r)::s, g => if i = j then localsAt i s (actions r g) else localsAt i s g

theorem integrate_mono (s : List (ι × Bool)) {f g : Plan ι → ℕ}
    (h : ∀ x, f x ≤ g x) : integrate s f ≤ integrate s g := by
  induction s generalizing f g with
  | nil => exact h _
  | cons p s ih =>
    obtain ⟨i,r⟩ := p
    rw [integrate,integrate]
    apply ih
    intro x
    cases r <;> simp [extendPlan,choices] <;> gcongr <;> apply h

theorem integrate_sum {α : Type} (s : List (ι × Bool)) (A : Finset α)
    (f : α → Plan ι → ℕ) :
    integrate s (fun x => ∑ a ∈ A, f a x) = ∑ a ∈ A, integrate s (f a) := by
  induction s generalizing f with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨i,r⟩ := p
    simp only [integrate]
    rw [← ih (fun a => extendPlan i r (f a))]
    apply congrArg (integrate s)
    funext x
    cases r <;> simp [extendPlan,choices,sum_add_distrib]

variable [Fintype ι]

private theorem factor_at (i : ι) (r : Bool) (g : ι → Totals → ℕ) (x : Plan ι) :
    extendPlan i r (fun y => ∏ j, g j (y j)) x =
      ∏ j, (Function.update g i (actions r (g i))) j (x j) := by
  let w := ∏ j ∈ univ.erase i, g j (x j)
  have hu (a : Totals → Totals) :
      (∏ j, g j (changeAt i a x j)) = g i (a (x i)) * w := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [changeAt,Function.update_self]
    exact congrArg _ (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  have ht : (∏ j ∈ univ.erase i, Function.update g i (actions r (g i)) j (x j)) = w :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [ht]
  cases r <;> simp [extendPlan,choices,actions,hu,add_mul]

theorem integrate_product (s : List (ι × Bool)) (g : ι → Totals → ℕ) :
    integrate s (fun x => ∏ i, g i (x i)) = ∏ i, localsAt i s (g i) := by
  induction s generalizing g with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨i,r⟩ := p
    rw [integrate,show extendPlan i r (fun x => ∏ j, g j (x j)) = _ from
      funext (factor_at i r g),ih]
    apply prod_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp [localsAt]
    · simp [localsAt,h]

#print axioms integrate_product
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
