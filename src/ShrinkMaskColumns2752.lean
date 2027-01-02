import Mathlib.Tactic.Eval
import Uniform2754PairedLowSelect

namespace Alias29.PairLite.Tape.P1.MaskColumns
set_option autoImplicit false

def pack (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack d n + (d n <<< (208*n))

def fits (d : Nat → Nat) (n : Nat) : Bool :=
  (List.range n).all fun i => decide (d i < 2^208)

def localDigit (mask : Nat) (B : Rates) (x y z i : Nat) : Nat :=
  let k := i / 3
  if (mask >>> (6*((9*x+y)*9+z)+k)) % 2 = 1 then
    B false (i%3) k x y z + 1
  else 0

def offers (mask : Nat) (B : Rates) : Columns := fun x y z =>
  if x < 9 ∧ y < 9 ∧ z < 9 then pack (localDigit mask B x y z) 18 else 0

def fitsSlice (mask : Nat) (B : Rates) (lo n : Nat) : Bool :=
  (List.range n).all fun j =>
    (List.range 9).all fun y =>
      (List.range 9).all fun z =>
        fits (localDigit mask B (lo+j) y z) 18

def wideDigit (B : Rates) (i : Nat) := B true (i%3) (i/3) 0 0 0

def enormous (B : Rates) (q : Nat) := pack (wideDigit B) (3*(q+1))


private def maskVals : Array Nat := #[0, 6, 7, 15, 14, 2, 12, 4, 30, 31, 28, 3, 62, 8, 63, 60, 24, 1]

def decMask (s : String) : Nat :=
  let arr := s.toList.foldl (fun (a : Array Nat) ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 36 else v - 37
    if d < 18 then a.push (maskVals.getD d 0)
    else
      let (dist, len) :=
        if d < 42 then (1, d - 17)
        else if d < 66 then (9, d - 41)
        else (81, d - 65)
      (List.range len).foldl (fun acc _ => acc.push (acc.getD (acc.size - dist) 0)) a) #[]
  arr.foldr (fun c acc => (acc <<< 6) + c) 0

end Alias29.PairLite.Tape.P1.MaskColumns
