import Uniform2754HighSourceOrderedEventOrdEarlyChoices

/-! Index the occurrence expansion by active binary subtrees. A missing
branch needs no labels below it. An illegal choice gets zero mass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Choice
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

inductive Shape
  | off
  | on (left right : Shape)
  deriving DecidableEq

namespace Shape

def pair : Shape × Shape ↪ Shape where
  toFun p := on p.1 p.2
  inj' := by
    rintro ⟨l,r⟩ ⟨x,y⟩ h
    cases h
    rfl

def trees : ℕ → Finset Shape
  | 0 => {off}
  | n+1 => insert off (((trees n) ×ˢ (trees n)).map pair)

theorem off_mem (n : ℕ) : off ∈ trees n := by
  cases n <;> simp [trees]

theorem trees_sum (n : ℕ) (f : Shape → PinFlow Pin) :
    ∑ z ∈ trees (n+1), f z =
      f off + ∑ l ∈ trees n, ∑ r ∈ trees n, f (on l r) := by
  have h : off ∉ ((trees n ×ˢ trees n).map pair) := by
    simp [pair]
  rw [trees,sum_insert h,sum_map,sum_product]
  rfl

theorem not_both_off (n : ℕ) (f g : Shape → PinFlow Pin)
    (hf : f off = 1) (hg : g off = 1) :
    (∑ l ∈ trees n, ∑ r ∈ trees n, if l = off ∧ r = off then 0 else f l * g r) =
      (∑ l ∈ trees n, f l) * (∑ r ∈ trees n, g r) - 1 := by
  have h (l r : Shape) : (if l = off ∧ r = off then 0 else f l * g r) =
      f l * g r - (if l = off then if r = off then 1 else 0 else 0) := by
    by_cases hl : l = off <;> by_cases hr : r = off <;> simp [hl,hr,hf,hg]
  simp only [h, sum_sub_distrib, ← mul_sum, ← sum_mul]
  have hx (l : Shape) :
      (∑ r ∈ trees n, if l = off then if r = off then (1 : PinFlow Pin) else 0 else 0) =
        if l = off then 1 else 0 := by
    by_cases hl : l = off <;> simp [hl,off_mem]
  simp [hx,off_mem]

variable (R : ℕ → Slice) (E : Field) (A : Finset Pin)

def visit : Shape → ℕ → Site → Site → Choice
  | off, _, _, _ => idle
  | on l r, t, x, c =>
    let h := if (t+1,c) ∈ A then [(t+1,c)] else []
    let legal := if (t+1,c) ∈ A then (gates R A).legal t x c else ¬(l = off ∧ r = off)
    let charge := if c ∉ R (t+1) ∧ legal then E t c else 0
    both ⟨h,charge⟩ (both (visit l (t+1) c (step c false)) (visit r (t+1) c (step c true)))

theorem visit_off (t : ℕ) (x c : Site) : (visit R E A off t x c).atom = 1 := atom_idle

theorem visit_on (l r : Shape) (t : ℕ) (x c : Site) :
    (visit R E A (on l r) t x c).atom =
      let a := (visit R E A l (t+1) c (step c false)).atom
      let b := (visit R E A r (t+1) c (step c true)).atom
      if c ∈ R (t+1) then 0 else
        C (E t c) * (if (t+1,c) ∈ A then
          if (gates R A).legal t x c then X (t+1,c) * (a*b) else 0
        else if l = off ∧ r = off then 0 else a*b) := by
  rw [visit, atom_both, atom_both]
  dsimp only
  split_ifs <;> simp_all [atom, mul_assoc]

theorem expansion (n t : ℕ) (x c : Site) :
    (∑ z ∈ trees n, (visit R E A z t x c).atom) = 1 + live R E A n t x c := by
  induction n generalizing t x c with
  | zero => simp [trees,visit_off,live]
  | succ n ih =>
    rw [trees_sum, visit_off, live]
    by_cases hr : c ∈ R (t+1)
    · simp [hr,visit_on]
    by_cases hp : (t+1,c) ∈ A
    · by_cases hl : (gates R A).legal t x c
      · simp only [visit_on,hr,hp,hl,if_false,if_true,← mul_sum,← sum_mul,ih]
      · simp [visit_on,hr,hp,hl]
    · simp only [visit_on,hr,hp,if_false,← mul_sum]
      rw [not_both_off n _ _ (visit_off _ _ _ _ _ _) (visit_off _ _ _ _ _ _),ih,ih]
      ring

#print axioms expansion
end Shape
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
