import LateDirectSlice
import LateDirectTermRows

namespace Uniform2754.LateProduct.Fast.Bank.Atoms
open _root_.Alias29
set_option maxRecDepth 16000

abbrev Coeff := Nat × Nat
abbrev Atom := Nat × Coeff × Coeff × Coeff × Coeff

structure BankData where
  header : Nat → Nat
  body : Nat → Nat

def index (c : Nat) (a j neg : Bool) :=
  8*c + 4*j.toNat + 2*a.toNat + neg.toNat

def read (q : Nat) : Atom :=
  let word := fun i => (q >>> (20*i)) &&& (2^20-1)
  let cell := fun i => (word i,word (i+1))
  (word 0,cell 1,cell 3,cell 5,cell 7)

def entry (D : BankData) (h r : Nat) :=
  Run.arg ((h >>> 9)+r) fun j =>
  Run.arg ((D.body (j >>> 5) >>> (180*(j &&& 31))) &&& (2^180-1)) read

def list (D : BankData) (c : Nat) (a j neg : Bool) :=
  let h := D.header (index c a j neg)
  (List.range (h &&& 511)).map (entry D h)

def line (R : Nat) (p : Coeff) := p.1 + p.2 * R

def ask (v : Bool) (z : Nat) := if v then 259200*(32400+z) else 2

def pay (i a j : Bool) (e l R T L : Nat) (r : Atom) :=
  let x := line R r.2.1
  let y := line R r.2.2.1
  let z := line R r.2.2.2.1
  let w := line R r.2.2.2.2
  r.1 * (w^l * (y+z)^e) * (ask i y * (ask a z * (ask j w * 2))) *
    PairLite.series (T*x) L

def twice (v : Bool) := if v then 2 else 0

def factor (i a j : Bool) (e l : Nat) :=
  (if i || a || j then 1 else 4) *
    (l.descFactorial (twice j) * e.descFactorial (twice i + twice a))

def part (D : BankData) (c : Nat) (i a j neg : Bool) (e l R T L : Nat) :=
  let f := factor i a j e l
  if f = 0 then 0 else
  Run.arg (D.header (index c a j neg)) fun h =>
    f * Run.total (fun r => pay i a j (e-(twice i+twice a)) (l-twice j) R T L
      (entry D h r)) (h &&& 511)

def batch (D : BankData) (c : Nat) (i o neg : Bool) (e l R T L : Nat) :=
  let term := fun a j => part D c i a j neg e l R T L
  (if o then
    (if 2 ≤ c then term true true else 0) +
    (if 1 ≤ c then term true false else 0) +
    (if 2 ≤ c then term false true else 0)
   else 0) + (if i = o then term false false else 0)

def record (D : BankData) (c : Nat) (i o neg : Bool) (e l : Nat) :=
  let X := batch D c i o neg e l 1 1 (8-(e+l)) + 1
  (X,batch D c i o neg e l X (X^9) (8-(e+l)))

def digit (D : BankData) (c : Nat) : TermRows.Digit := fun i o k e l s =>
  Run.arg e fun e => Run.arg l fun l =>
  let one := fun neg =>
    let v := record D c i o neg e l
    ((v.2 / (v.1^9)^k) % v.1^9) / v.1^s % v.1
  one false - one true

end Uniform2754.LateProduct.Fast.Bank.Atoms
