import Uniform2754LightKernelWords
import Uniform2754LightMatrixBank

/-! UNTESTED. The low output suppresses both low tags. The only way
to charge either low column is the terminal merge into column zero. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightKernelWords Uniform2754.LightCost

theorem ticket_slot (M : Bank) (k e l s : Nat) (h : Bool) (t : Fin 4) :
    readSlot (ticket M) k e l s h t =
      if h = false ∧ t.val < 2 then 0 else readSlot (continuation M false) k e l s h t := by
  by_cases mute : h = false ∧ t.val < 2
  · simp only [readSlot, ticket, if_pos mute, AgeWords.read, Nat.zero_shiftRight, Nat.zero_mod, ite_self]
  · simp only [readSlot, ticket, if_neg mute]

private theorem vanish (f : Nat → Nat) (m : Nat) (zero : ∀ s < m, f s = 0) :
    sumTo f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumTo, ih (fun s hs => zero s (by omega)), zero m (by omega), Nat.add_zero]

def ticketTail (M : Bank) (p : Nat → Nat → Nat) (k n e g : Nat) :=
  let f := readSlot (continuation M false) k e (n-e) (k+n) false
  (f 2 + f 3) * p g 0 ^ (k+n)

theorem ticket_low (M : Bank) (p : Nat → Nat → Nat) (k n e g d : Nat)
    (low : g < 3) (tag : d < 2) :
    cell (ticket M) p k n e g d =
      if min (k+n) 2 = g ∧ d = 0 then ticketTail M p k n e g else 0 := by
  have side : decide (3 ≤ g) = false := decide_eq_false (by omega)
  simp only [cell, side]
  rw [sumTo, vanish _ (k+n) ?_, Nat.zero_add]
  · by_cases group : min (k+n) 2 = g
    · by_cases zero : d = 0 <;>
        simp [hit, Bool.toNat, group, zero, ticket_slot, ticketTail, Nat.add_mul,
          show ¬ (3 : Fin 4).val < 2 by decide]
    · simp [hit, Bool.toNat, group]
  · intro s hs
    have ne : s ≠ k+n := by omega
    have small : d < 4 := by omega
    simp [hit, Bool.toNat, ne, small, ticket_slot, tag]

#print axioms ticket_low
end Uniform2754.LightMatrixBank
