import Uniform2754PairedLowUpper
namespace Alias29.PairLite.Tape.P1
open FastRows
def row6 (s : Nat) (G : Gain) (j : Nat) :=
  let pair := fun t => (G false t j <<< s) + G true t j
  (pair 0 <<< (4*s)) + (pair 1 <<< (2*s)) + pair 2
def six (s : Nat) (G : Gain) : Nat → Nat
  | 0 => 0
  | j+1 => (six s G j <<< (6*s)) + row6 s G j
def sum6 (G : Gain) (j : Nat) :=
  G false 0 j + G true 0 j + G false 1 j + G true 1 j + G false 2 j + G true 2 j
def lite (B : Rates) (f k x y d e : Nat) :=
  let g := canon (k+d) (fun a => gain B false (if f=2 then 1 else f) a x y)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (slab9 k d i).1
  if cap=0 then 0 else
  if cap * canon (k+d) (fun t => acc (sum6 g) (t+1)) < 2^s then
    let p := (slab9 k d i).2 * canon (k+d) (fun t => six (365+20*t) g (t+1))
    roundUp (field s p (m*e+(m-1))) (unit 9 (k+d))
  else slabPay registered 16 9 k d false i g e
def row9 (B : Rates) := memo (fun _ f k x y z =>
  let n := 17-k-size x
  let L := fun d => canon (clipped n d y) (fun r => lite B f k x r d)
  compose 16 9 8 n y z L (ceiling9 B f k))
end Alias29.PairLite.Tape.P1
-- probe mintest 1231
