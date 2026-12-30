import Uniform2754PairedLowBatch
namespace Alias29.PairLite.Tape.P1.ClosedMatrix
open FastRows
set_option maxRecDepth 65000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 650000
def slab9 (k d : Nat) (i : Bool) : Nat × Nat :=
  (capital registered 16 9 k d false i,slab registered 16 9 k d false i)
theorem slab9_eq (k d : Nat) (i : Bool) :
    slab9 k d i = (capital registered 16 9 k d false i, slab registered 16 9 k d false i) := rfl
#print axioms slab9_eq

def lit (B : Rates) (f k x y d e : Nat) :=
  let g := canon (k+d) (fun a => gain B false (if f=2 then 1 else f) a x y)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (slab9 k d i).1
  if cap=0 then 0 else
  if cap * acc (flat g) m < 2^s then
    let p := (slab9 k d i).2 * forward s (flat g) m
    roundUp (field s p (m*e+(m-1))) (unit 9 (k+d))
  else slabPay registered 16 9 k d false i g e
def lits (B : Rates) := memo (fun _ f k x y z =>
  let n := 17-k-size x
  let L := fun d => canon (clipped n d y) (fun r => lit B f k x r d)
  let U := fun d => peak (sharing registered 16 9 B false true f k 0 0 d) d
  compose 16 9 8 n y z L U)
end Alias29.PairLite.Tape.P1.ClosedMatrix
