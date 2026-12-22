import Uniform2754LightFoldCell
import Uniform2754LightHighTail

/-! UNTESTED. Store just two blocks of six expensive cells. Low groups
use the single-age path. The high continuation's low tags use its tail. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightKernelWords

def sixTest (M : Bank) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat) :=
  (List.range 2).all fun j => (List.range 6).all fun a =>
    v (6*j+a) == foldCell (continuation M (decide (4 ≤ a))) p k n e
      (3*j+2) (if a < 4 then a else a-2)

def sixRead (M : Bank) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat)
    (h : Bool) (g d : Nat) :=
  if h = true ∧ d < 2 then highTail M p k n e g d
  else if g%3 = 2 then v (6*(g/3) + if h then 2+d else d)
  else foldCell (continuation M h) p k n e g d

theorem sixRead_eq (M : Bank) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat)
    (ok : sixTest M p k n e v = true) (h : Bool) (g d : Nat) (hg : g < 6) (hd : d < 4) :
    sixRead M p k n e v h g d = foldCell (continuation M h) p k n e g d := by
  simp only [sixTest, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  unfold sixRead
  split
  · rename_i mute
    rw [mute.1, foldCell_eq, flatCell_eq, shortCell_eq, highTail_eq M p k n e g d mute.2]
  rename_i unmuted
  split
  · rename_i top
    have group : 3*(g/3)+2 = g := by omega
    cases h with
    | false =>
      have a := ok (g/3) (by omega) d (by omega)
      rw [group, if_pos hd, decide_eq_false (show ¬4 ≤ d by omega)] at a
      exact a
    | true =>
      have lo : 2 ≤ d := by simpa only [true_and, Nat.not_lt] using unmuted
      have a := ok (g/3) (by omega) (2+d) (by omega)
      rw [group, if_neg (show ¬2+d < 4 by omega), show 2+d-2 = d by omega,
        decide_eq_true (show 4 ≤ 2+d by omega)] at a
      exact a
  · rfl

#print axioms sixRead_eq
end Uniform2754.LightMatrixBank
