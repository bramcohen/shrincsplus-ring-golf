import Uniform2754PairedLowJoined
namespace Alias29.PairLite.Tape.P1
open FastRows
def batchCharge (u b : Nat) (B : Rates) (next : Bool) (f k x y d e : Nat) :=
  let a := k+d
  let g := canon a (fun a => canon (if f=2 then 1 else f) (fun r => gain B next r a x y))
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := capital registered u b k d false i
  if cap=0 then 0 else
  if cap * canon a (fun t => acc (flat g) ((t+1)*6)) < 2^s then
    let p := slab registered u b k d false i * canon a (fun t => forward (365+20*t) (flat g) ((t+1)*6))
    roundUp (field s p (m*e+(m-1))) (unit b a)
  else slabPay registered u b k d false i g e
def joinedBatch (u b q D : Nat) (B : Rates) (f k x y z : Nat) :=
  canon (q-k-size x) fun n =>
    let L := fun d => canon (clipped n d y) (fun r => batchCharge u b B false f k x r d)
    let U := fun d => peak (batchCharge u b B true f k 0 0 d) d
    compose u b D n y z L U
def batchStep (u b q D : Nat) (B : Rates) := memo (fun w f k x y z =>
  if w then broad registered u b q B f k
  else if x<9 ∧ y<9 ∧ z<9 ∧ k+size x+size y+size z ≤ q then joinedBatch u b q D B f k x y z
  else price registered u b q D B f k x y z)
end Alias29.PairLite.Tape.P1
