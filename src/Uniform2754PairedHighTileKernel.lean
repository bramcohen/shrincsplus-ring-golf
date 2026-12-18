import Uniform2754PairedHighBatch
import Alias29ContactsPairTapeShared
namespace Alias29.PairLite.Tape.P2Kernel.Tile
open FastRows
abbrev Arrivals := Nat → Nat → Nat → Nat
def narrow (u b : Nat) (B : Rates) (f k d : Nat) :=
  peak (sharing registered u b B false true f k 0 0 d) d

def arrival (u b : Nat) (B : Rates) (f k d : Nat) :=
  let g := reducedGain B (if f=2 then 1 else f)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := capital registered u b k d false i
  if cap * canon (k+d) (fun t => acc (flat g) ((t+1)*6)) < 2^s then
    let p := slab registered u b k d false i * canon (k+d) (fun t => forward (365+20*t) (flat g) ((t+1)*6))
    peak (fun e => roundUp (field s p (m*e+(m-1))) (unit b (k+d))) d
  else peak (slabPay registered u b k d false i g) d

def cell (u b q D : Nat) (B : Rates) (A : Arrivals) (k x f y z : Nat) :=
  canon (q-k-size x) fun n =>
    let L := fun d => canon (clipped n d y) (fun r => sharing registered u b (memo B) false false f k x r d)
    let U := fun d => if D ≤ d ∧ d ≤ q-k then A f k d else narrow u b B f k d
    compose u b D n y z L U

def checkLocal (u b q D : Nat) (B C : Rates) (A : Arrivals) (k : Nat) :=
  (List.range 9).all fun x => (List.range 3).all fun f =>
    (List.range (if b ≤ 1 then 1 else 9)).all fun y =>
      (List.range (if b ≤ 2 then 1 else 9)).all fun z =>
        decide (cell u b q D B A k x f y z ≤ C false f k x y z)

def checkTail (u b : Nat) (B : Rates) (A : Arrivals) (k f lo n : Nat) :=
  (List.range n).all fun j => decide (arrival u b B f k (lo+j) = A f k (lo+j))

end Alias29.PairLite.Tape.P2Kernel.Tile
