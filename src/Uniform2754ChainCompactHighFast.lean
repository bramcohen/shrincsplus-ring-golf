import Uniform2754ChainCompactHigh
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Compact
open FastRows

def capGain (B : Rates) (f s j : Nat) :=
  reducedGain B f false j s + reducedGain B f true j s

def basisWide (u b d : Nat) (i : Bool) (j : Nat) :=
  Bare.claim (starts u b) d 0 true (1 <<< 560) i j

def columns (u b q : Nat) :=
  tab (q+1) fun d => tab 6 fun j => basisWide u b d (decide (3≤j)) (j%3)

def costWide (u b : Nat) (B : Rates) (cs : Array (Array Nat)) (f k d : Nat) :=
  if k+d < 7 then sharedCharge registered u b B true f k d else
  let P := (15+(1 <<< 560 : Nat))^k
  let v := cs.getD d #[]
  let total := acc (fun j =>
      let w := P * v.getD ((if f=2 then 3 else 0)+j) 0
      acc (fun s => field 560 w s * capGain B f s j) (k+d+1)) 3
  roundUp total (8*16^(k+d+1))

def wideFast (u b q : Nat) (B : Rates) :=
  let cs := columns u b q
  pack3 208 (q+1) fun k f =>
    let n := q-k
    let R := 1+broadMass n 1 1
    let M := broadMass n R 0
    bottom 2048 (fun d => (M / R^d % R) * costWide u b B cs f k d) n

def mid (u b : Nat) (B : Rates) (f k d : Nat) :=
  let s := stride k d
  let n := nr k d
  let p := slab registered u b k d false (decide (f=2)) *
    forward s (flat (reducedGain B f)) n
  roundUp (peak (fun e => field s p (n*e+(n-1))) d) (unit b (k+d))

def tailFast (u b q D : Nat) (B : Rates) :=
  tab 6 fun k => pack3 416 (q+1-k) fun d f =>
    if d<D then 0 else if d<13 then mid u b B f k d else Mass.upperFast u b B f k d

def buildFast (u b q D : Nat) (next : Rates) : Sheet :=
  let v := data q next
  let B := load v
  let A := tailFast u b q D B
  (locals u b q D B A,A.toList,wideFast u b q B)

end Alias29.PairLite.Tape.P2Kernel.Tile.Compact
