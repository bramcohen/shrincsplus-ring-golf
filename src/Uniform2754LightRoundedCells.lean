import Uniform2754LightKernelShort

/-! UNTESTED. Each triple owns a single packed integer and its bit layout.
The comparison uses the decoded price, including any discarded low bits. -/
namespace Uniform2754.LightKernelWords
open Uniform2754.LightRows

structure Block where
  bits : Nat
  shift : Nat
  data : Nat

def Block.upper (B : Block) (g d : Nat) :=
  AgeWords.read B.bits (4*g+d) B.data <<< B.shift

def Block.accepts (B : Block) (M : Words) (p : Nat → Nat → Nat) (k n e : Nat) :=
  (List.range 6).all fun g => (List.range 4).all fun d =>
    decide (shortCell M p k n e g d ≤ B.upper g d)

theorem Block.sound (B : Block) (M : Words) (p : Nat → Nat → Nat) (k n e : Nat)
    (ok : B.accepts M p k n e = true) (g : Nat) (hg : g < 6) (d : Nat) (hd : d < 4) :
    cell M p k n e g d ≤ B.upper g d := by
  unfold accepts at ok
  have row := List.all_eq_true.mp ok g (List.mem_range.mpr hg)
  have entry := List.all_eq_true.mp row d (List.mem_range.mpr hd)
  rw [← shortCell_eq]
  exact of_decide_eq_true entry

#print axioms Block.sound
end Uniform2754.LightKernelWords
