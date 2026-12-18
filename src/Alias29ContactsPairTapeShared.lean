import Alias29ContactsPairTapeColumn
namespace Alias29.PairLite.Tape
open FastRows
def sharing (A : Cells) (u b : Nat) (B : Rates) (w next : Bool) (f k x y d e : Nat) :=
  let g := canon (k+d) (fun a => gain B next (if f=2 then 1 else f) a x y)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := capital A u b k d w i
  if cap=0 then 0 else
  if cap * acc (flat g) m < 2^s then
    let p := slab A u b k d w i * forward s (flat g) m
    roundUp (field s p (m*e+(m-1))) (unit b (k+d))
  else slabPay A u b k d w i g e
def joined (A : Cells) (u b q D : Nat) (B : Rates) (f k x y z : Nat) :=
  let n := q-k-size x
  let L := fun d => canon (clipped n d y) (fun r => sharing A u b B false false f k x r d)
  let U := fun d => peak (sharing A u b B false true f k 0 0 d) d
  compose u b D n y z L U
end Alias29.PairLite.Tape
