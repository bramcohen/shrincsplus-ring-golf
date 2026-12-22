import Uniform2754LightFlatSlot
import Uniform2754LightRoundedCells

/-! UNTESTED. Share one scanner between exact continuation tiles and
rounded ticket tiles. Both read the requested digits directly. -/
namespace Uniform2754.LightKernelWords
open Uniform2754.LightRows Uniform2754.LightCost

def flatCell (M : Words) (p : Nat → Nat → Nat) (k n e g d : Nat) :=
  let h := decide (3 ≤ g)
  let term := fun s => hit (k+n) s g d h fun t =>
    flatSlot M k e (n-e) s h t * (p g 0 ^ s * p g 1 ^ (k+n-s))
  let a := g%3
  if a < 2 then
    if a < k+n+1 then term a else 0
  else sumTo term (k+n+1)

theorem flatCell_eq (M : Words) (p : Nat → Nat → Nat) (k n e g d : Nat) :
    flatCell M p k n e g d = shortCell M p k n e g d := by
  simp only [flatCell, flatSlot_eq, shortCell, cell]

def flatTest (M : Words) (p : Nat → Nat → Nat) (k n e : Nat)
    (test : Nat → Nat → Nat → Bool) :=
  (List.range 6).all fun g => (List.range 4).all fun d =>
    test g d (flatCell M p k n e g d)

theorem flatTest_exact (M : Words) (p : Nat → Nat → Nat) (k n e : Nat)
    (v : Nat → Nat → Nat) :
    flatTest M p k n e (fun g d x => v g d == x) = shortCheck M p k n e v := by
  simp only [flatTest, flatCell_eq, shortCheck]

theorem flatTest_upper (M : Words) (p : Nat → Nat → Nat) (k n e : Nat) (B : Block) :
    flatTest M p k n e (fun g d x => decide (x ≤ B.upper g d)) = B.accepts M p k n e := by
  simp only [flatTest, flatCell_eq, Block.accepts]

#print axioms flatTest_exact
#print axioms flatTest_upper
end Uniform2754.LightKernelWords
