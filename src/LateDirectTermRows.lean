import Mathlib.Data.Nat.Choose.Basic
import LateDirectBankRows

namespace Uniform2754.LateProduct.Fast.Bank.TermRows

abbrev Digit := Bool → Bool → Nat → Nat → Nat → Nat → Nat

def last : Digit := fun i o k e l s =>
  let r := digit 5 k e l i true
  if o then r 2 s else r 0 s + 2 * r 1 s

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => total f m + f m

def merged (r : Digit) (i : Bool) (k d s : Nat) :=
  total (fun e => d.choose e * (r i true k e (d-e) s + r i false k e (d-e) s)) (d+1)

def test (F P : Table) (r : Digit) (f : Nat) (i : Bool) (d : Nat) :=
  every (fun k =>
    let sub := fun e =>
      let one := fun o => check F (fine (6+f) k e (d-e) i o 0)
        (r i o k e (d-e)) (k+d+1)
      one true && one false
    (decide (4 ≤ k) || every sub (d+1)) &&
      check P (pool (6+f) k d i false) (merged r i k d) (k+d+1)) (9-d)

end Uniform2754.LateProduct.Fast.Bank.TermRows
