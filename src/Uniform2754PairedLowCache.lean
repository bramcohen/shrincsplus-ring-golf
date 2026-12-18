import Uniform2754PairedLowSparse
namespace Alias29.PairLite.Tape.P1
open FastRows
abbrev Columns := Nat → Nat → Nat → Nat
def digit (z f k : Nat) := (z >>> (208 * (3*k+f))) % 2^208
def lookup (C : Columns) (B : Rates) : Rates := fun w f k x y z =>
  if w=false ∧ f<3 ∧ k<6 ∧ x<9 ∧ y<9 ∧ z<9 then
    let t := digit (C x y z) f k
    if t=0 then B false f k x y z else t-1
  else B w f k x y z
def test (B : Rates) (C : Columns) (lo n : Nat) :=
  (List.range n).all fun j =>
    let x := lo+j
    (List.range 9).all fun y =>
      (List.range 9).all fun z =>
        if C x y z = 0 then true else
        (List.range 6).all fun k =>
          (List.range 3).all fun f =>
            let t := digit (C x y z) f k
            if t=0 then true else decide (B false f k x y z = t-1)
def restart (u q D m : Nat) (B : Rates) : Nat → Rates
  | 0 => B
  | n+1 => memo (fun w f k x y z => if w then broad registered u (10-(m+n)) q (restart u q D m B n) f k
    else row registered u (10-(m+n)) q D (restart u q D m B n) f k x y z)
end Alias29.PairLite.Tape.P1
