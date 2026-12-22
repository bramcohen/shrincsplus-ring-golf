import Uniform2754LightKernelWords

/-! UNTESTED. The two low age classes on each side contain at most one index. -/
namespace Uniform2754.LightKernelWords
open Uniform2754.LightCost Uniform2754.LightRows

private theorem singleAge (f : Nat → Nat) (a : Nat) (zero : ∀ s, s ≠ a → f s = 0) (n : Nat) :
    sumTo f n = if a < n then f a else 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, ih]
    by_cases same : n = a
    · subst n
      simp
    · rw [zero n same, Nat.add_zero]
      by_cases lt : a < n
      · rw [if_pos lt, if_pos (by omega)]
      · rw [if_neg lt, if_neg (by omega)]

def shortCell (M : Words) (p : Nat → Nat → Nat) (k n e g d : Nat) :=
  let h := decide (3 ≤ g)
  let a := g%3
  if a < 2 then
    if a < k+n+1 then hit (k+n) a g d h (fun t =>
      readSlot M k e (n-e) a h t * (p g 0 ^ a * p g 1 ^ (k+n-a)))
    else 0
  else cell M p k n e g d

theorem shortCell_eq (M : Words) (p : Nat → Nat → Nat) (k n e g d : Nat) :
    shortCell M p k n e g d = cell M p k n e g d := by
  by_cases low : g%3 < 2
  · simp only [shortCell, if_pos low, cell]
    symm
    apply singleAge _ (g%3)
    intro s ne
    have miss (h : Bool) : 3*h.toNat + min s 2 ≠ g := by
      cases h <;> simp [Bool.toNat] <;> omega
    exact if_neg (miss _)
  · simp only [shortCell, if_neg low]

def shortCheck (M : Words) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat → Nat) :=
  (List.range 6).all fun g => (List.range 4).all fun d =>
    v g d == shortCell M p k n e g d

theorem shortCheck_eq (M : Words) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat → Nat) :
    shortCheck M p k n e v = check M p k n e v := by
  simp only [shortCheck, check, shortCell_eq]

#print axioms shortCheck_eq
end Uniform2754.LightKernelWords
