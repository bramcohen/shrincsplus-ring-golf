import Uniform2754PairedHighMass
import Mathlib.Tactic.Eval
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Compact
open FastRows
set_option maxHeartbeats 2400000
set_option maxRecDepth 50000
section
/- These evaluable functions generate *candidate* table values. The kernel still checks
every original inequality against those values in the existing stage modules. -/
def tab {α : Type} (n : Nat) (f : Nat → α) := (Array.range n).map f
def pack (s : Nat) (v : Array Nat) := v.foldr (fun x y => x + (y <<< s)) 0
def pack3 (s n : Nat) (v : Nat → Nat → Nat) :=
  pack s (tab (3*n) fun t => v (t/3) (t%3))

def terminal (q : Nat) : Rates := fun w f k x y z =>
  if f=0 then 0 else
  let n := q-k-size x
  let L := if w then broadRates (q-k) else endRates n y z
  let g := if f=2 then (if w then 64*(q-k)*(q-k-1) else mass n y z 1 ^ 2 - mass n y z 2)
    else 2048^2
  let run := L.foldr (fun j (a : Array Nat) =>
      tab 5 fun r => (2048-6*j)*a.getD r 0 + 6*j*a.getD (min 4 (r+1)) 0)
    (tab 5 (cellInt k (decide (f=2))))
  roundUp (g * run.getD 0 0 * 2^192) (2048^2 * (2048^L.length * cellDen))

def data (q : Nat) (B : Rates) : Array Nat × Array Nat :=
  let big := tab ((q+1)*3) fun j => B true (j%3) (j/3) 0 0 0
  let small := tab (6*9*9*9*3) fun j =>
    B false (j%3) (j/2187) (j/243%9) (j/27%9) (j/3%9)
  (big,small)

def load (d : Array Nat × Array Nat) : Rates :=
  fun w f k x y z =>
    if w then d.1.getD (3*k+f) 0
    else d.2.getD (2187*k+243*x+27*y+3*z+f) 0

def YC (b : Nat) := if b≤1 then 1 else 9
def ZC (b : Nat) := if b≤2 then 1 else 9

def tails (u b q D : Nat) (B : Rates) :=
  tab 6 fun k => pack3 416 (q+1-k) fun d f =>
    if d<D then 0 else Mass.quick u b B f k d

def wide (u b q : Nat) (B : Rates) :=
  pack3 208 (q+1) fun k f => sharedBroad u b q B f k

/-- Row of the discrete polynomial, low bivariate terms then collapsed high terms. -/
def coeff (u b D n y z : Nat) :=
  let s := (localMass u b n y z 1 1).log2 + 1
  let R := 1 <<< s
  let left := localMass u b n y z (R^(D+1)) (R^D)
  let right := localMass u b n y z R R
  tab (n+1) fun d =>
    let scale := (den u b)^(n-d)
    if d<D then tab (d+1) fun e => field s left (D*d+e) * scale
    else #[field s right d * scale]

def matrices (u b D k : Nat) :=
  tab (2*D) fun j => slab registered u b k (j/2) false (decide (j%2=1))

def debit (b : Nat) (B : Rates) (m : Array Nat) (k x y f d : Nat) :=
  let s := stride k d
  let n := nr k d
  let g := gain B false f (k+d) x y
  let prod := m.getD (2*d + if f=2 then 1 else 0) 0 * forward s (flat g) n
  tab (d+1) fun e => roundUp (field s prod (n*e+(n-1))) (unit b (k+d))

def dot (v w : Array Nat) :=
  (Array.range v.size).foldl (fun r j => r + v.getD j 0 * w.getD j 0) 0

def sum (d : Nat) (v w : Array (Array Nat)) :=
  roundUp ((Array.range v.size).foldl (fun r j => r + dot (v.getD j #[]) (w.getD j #[])) 0) d

def locals (u b q D : Nat) (B : Rates) (A : Array Nat) :=
  let yc := YC b
  let zc := ZC b
  let c := (fun r => tab yc fun y => tab zc fun z => coeff u b D (q-r) y z)
  let data := tab 10 c
  (tab 6 fun k =>
    let m := matrices u b D k
    let a := A.getD k 0
    (tab yc fun y =>
      pack (208*3*zc) (tab 9 fun x =>
        let r := k+size x
        let n := q-r
        let h := (den u b)^n
        let v := ((data.getD r #[]).getD y #[])
        let t := tab 3 fun f => tab (n+1) fun d =>
          if d<D then debit b B m k x (clipped n d y) f d else #[field 416 a (3*d+f)]
        pack3 208 zc (fun z f => sum h (v.getD z #[]) (t.getD f #[])))).toList
    ).toList.flatten

abbrev Sheet := List Nat × List Nat × Nat
def build (u b q D : Nat) (next : Rates) : Sheet :=
  let v := data q next
  let B := load v
  let A := tails u b q D B
  (locals u b q D B A, A.toList, wide u b q B)

def output (b : Nat) (s : Sheet) : Rates := fun w f k x y z =>
  if w then field 208 s.2.2 (3*k+f)
  else field 208 (s.1[k*YC b+y]?.getD 0) (3*ZC b*x+3*z+f)
end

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
