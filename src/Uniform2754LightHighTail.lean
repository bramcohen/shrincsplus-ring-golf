import Uniform2754LightTicketTail

/-! UNTESTED. The high continuation suppresses the two low tags on
both output sides. Its only low-column contribution is the last age. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightKernelWords Uniform2754.LightCost

theorem high_mute (M : Bank) (k e l s : Nat) (h : Bool) (t : Fin 4) (ht : t.val < 2) :
    readSlot (continuation M true) k e l s h t = 0 := by
  simp [readSlot, continuation, ht, AgeWords.read]

private theorem emptyAges (f : Nat → Nat) (n : Nat) (h : ∀ s < n, f s = 0) :
    sumTo f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, ih (fun s hs => h s (by omega)), h n (by omega), Nat.add_zero]

def highTail (M : Bank) (p : Nat → Nat → Nat) (k n e g d : Nat) :=
  let h := decide (3 ≤ g)
  let f := readSlot (continuation M true) k e (n-e) (k+n) h
  if 3*h.toNat + min (k+n) 2 = g ∧ d = 0 then
    (f 2 + f 3) * p g 0 ^ (k+n)
  else 0

theorem highTail_eq (M : Bank) (p : Nat → Nat → Nat) (k n e g d : Nat) (tag : d < 2) :
    cell (continuation M true) p k n e g d = highTail M p k n e g d := by
  simp only [cell]
  rw [sumTo, emptyAges _ (k+n) ?_, Nat.zero_add]
  · have zero := high_mute M k e (n-e) (k+n) (decide (3 ≤ g)) 0 (by decide)
    have one := high_mute M k e (n-e) (k+n) (decide (3 ≤ g)) 1 (by decide)
    by_cases group : 3*(decide (3 ≤ g)).toNat + min (k+n) 2 = g
    · by_cases hd : d = 0 <;> simp [hit, highTail, group, hd, zero, one, Nat.add_mul]
    · simp [hit, highTail, group]
  · intro s hs
    have ne : s ≠ k+n := by omega
    have small : d < 4 := by omega
    have muted := high_mute M k e (n-e) s (decide (3 ≤ g)) ⟨d,small⟩ tag
    simp [hit, ne, small, muted]

#print axioms highTail_eq
end Uniform2754.LightMatrixBank
