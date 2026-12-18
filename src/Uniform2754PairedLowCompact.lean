import Uniform2754PairedLowCompare
import Uniform2754PairedLowOpening
import Uniform2754PairedLowVector
namespace Alias29.PairLite.Tape.P1.Compact
open FastRows
abbrev Table := Nat → Nat → Bool → Nat × Nat
structure Data where
  low : Table
  high : Table
  broad : Table
def Verified (b Q D : Nat) (T : Data) :=
  (∀ (k : Fin 6) (d : Fin D) (i : Bool), T.low k.val d.val i =
    (capital registered 16 b k.val d.val false i,slab registered 16 b k.val d.val false i)) ∧
  (∀ (k : Fin 6) (d : Fin (Q+1)) (i : Bool), 8 ≤ d.val → k.val+d.val ≤ Q →
    coversMatrix 16 b k.val d.val i (T.high k.val d.val i).1 (T.high k.val d.val i).2 = true) ∧
  (∀ (k d : Fin (Q+1)) (i : Bool), k.val+d.val ≤ Q →
    T.broad k.val d.val i = (capital registered 16 b k.val d.val true i,slab registered 16 b k.val d.val true i))
def lowPay (T : Data) (q D b : Nat) (B : Rates) (f k x y d e : Nat) :=
  let g := canon (k+d) (fun a => gain B false (if f=2 then 1 else f) a x y)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (T.low k d i).1
  if k<6 ∧ d<D ∧ k+d≤q ∧ x<9 ∧ y<9 then
    if cap=0 then 0 else
    if cap * (if b=10 then acc (flat g) m else m * 2^208) < 2^s then
      let p := (T.low k d i).2 * canon (k+d) (fun t => six (365+20*t) g (t+1))
      roundUp (field s p (m*e+(m-1))) (unit b (k+d))
    else slabPay registered 16 b k d false i g e
  else sharing registered 16 b B false false f k x y d e
def highPay (T : Data) (q b : Nat) (B : Rates) (f k d : Nat) :=
  let g := canon (k+d) (fun a => gain B true (if f=2 then 1 else f) a 0 0)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (T.high k d i).1
  if d<8 ∨ 6≤k ∨ q<k+d then peak (sharing registered 16 b B false true f k 0 0 d) d
  else if cap * acc (flat g) m < 2^s then
    let p := (T.high k d i).2 * forward s (flat g) m
    roundUp (field s p (m-1)) (unit b (k+d))
  else peak (sharing registered 16 b B false true f k 0 0 d) d
def widePay (T : Data) (q b : Nat) (B : Rates) (f k d : Nat) :=
  let g := canon (k+d) (fun a => gain B true (if f=2 then 1 else f) a 0 0)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (T.broad k d i).1
  if q<k+d then sharing registered 16 b B true true f k 0 0 d 0 else
  if cap=0 then 0 else
  if cap * canon (k+d) (fun t => acc (flat g) ((t+1)*6)) < 2^s then
    let p := (T.broad k d i).2 * canon (k+d) (fun t => six (365+20*t) g (t+1))
    roundUp (field s p (m-1)) (unit b (k+d))
  else slabPay registered 16 b k d true i g 0
def stage (T : Data) (q D b : Nat) (B : Rates) := memo (fun w f k x y z =>
  if w then
    let n := q-k
    let R := 1+broadMass n 1 1
    bottom 2048 (fun d => (broadMass n R 0 / R^d % R) * widePay T q b B f k d) n
  else if x<9 ∧ y<9 ∧ z<9 ∧ k+size x+size y+size z ≤ q then
    let n := q-k-size x
    let L := fun d => canon (clipped n d y) (fun r => lowPay T q D b B f k x r d)
    compose 16 b D n y z L (highPay T q b B f k)
  else price registered 16 b q D B f k x y z)
end Alias29.PairLite.Tape.P1.Compact
