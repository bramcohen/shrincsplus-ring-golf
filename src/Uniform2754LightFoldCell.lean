import Uniform2754LightFlatTest
import Uniform2754LightMenuFold

/-! UNTESTED. Collapse the terminal tags before scaling. High groups
use a homogeneous fold and low groups retain their single-age lookup. -/
namespace Uniform2754.LightKernelWords
open Uniform2754.LightRows Uniform2754.LightCost

theorem hit_scale (c s g d : Nat) (h : Bool) (f : Fin 4 → Nat) (w : Nat) :
    hit c s g d h (fun t => f t * w) = hit c s g d h f * w := by
  by_cases group : 3*h.toNat + min s 2 = g
  · by_cases last : s = c
    · subst s
      by_cases zero : d = 0 <;> simp [hit, group, zero, Nat.add_mul]
    · by_cases small : d < 4 <;> simp [hit, group, last, small]
  · simp [hit, group]

def foldCell (M : Words) (p : Nat → Nat → Nat) (k n e g d : Nat) :=
  let h := decide (3 ≤ g)
  let f := fun s => hit (k+n) s g d h (flatSlot M k e (n-e) s h)
  let a := g%3
  if a < 2 then
    if a < k+n+1 then f a * (p g 0 ^ a * p g 1 ^ (k+n-a)) else 0
  else (menuFold (p g 0) (p g 1) f (k+n)).2

theorem foldCell_eq (M : Words) (p : Nat → Nat → Nat) (k n e g d : Nat) :
    foldCell M p k n e g d = flatCell M p k n e g d := by
  simp only [foldCell, menuFold_eq, flatCell, hit_scale]

#print axioms foldCell_eq
end Uniform2754.LightKernelWords
