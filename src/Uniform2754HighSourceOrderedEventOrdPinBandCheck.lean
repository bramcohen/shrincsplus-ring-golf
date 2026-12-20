import Uniform2754HighSourceOrderedEventOrdForestCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
namespace Band

def unit : Nat := 2^112
def read (v i : Nat) := (v >>> (128*i)) % (2^128)

/-- Input is the residue of the signed cyclic coordinate, in [0,2048]. -/
def index (z : Nat) :=
  let m := if z ≤ 1024 then z else 2049-z
  if m ≤ 7 then (z+7)%2049
  else if 1020 ≤ m then z-1005
  else if 510 ≤ m && m ≤ 514 then m-485
  else 30 + m%2

def slot (i : Nat) := index ((2*(2049-i))%2049)

structure Data where
  anchor : Nat → Nat
  edge : Nat → Nat
  raw : Nat → Nat

namespace Data
variable (v : Data)
def computeMass (anchor : Nat → Nat) (a : Rows) : Nat → Nat → Nat
  | 0, _ | 1, _ | _+2, 0 => 0
  | n+2, i+1 =>
    let t := n+2
    if t%6 == 1 then read (anchor t) i else
    let m := computeMass anchor a (n+1) (a.par t i 0+1) + computeMass anchor a (n+1) (a.par t i 1+1)
    let d := a.den t i * D
    (a.num t i * (m*D + a.src t i * unit) + d - 1) / d
def M (a : Rows) (t i : Nat) := computeMass v.anchor a t (i+1)
def E (t i : Nat) := read (v.edge t) (slot i)
def U (t i : Nat) := read (v.raw t) (slot i)
def incoming (a : Rows) (t i : Nat) :=
  v.M a (t-1) (a.par t i 0) + v.M a (t-1) (a.par t i 1)

def check (a : Rows) (t i : Nat) : Bool :=
  (a.num t i * (v.incoming a t i * D + a.src t i * unit) ≤
    v.M a t i * a.den t i * D) &&
  (a.num t i * unit ≤ v.E t i * a.den t i) &&
  (if a.src t i == 0 then v.M a t i else v.E t i) ≤ v.U t i
end Data
end Band
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
