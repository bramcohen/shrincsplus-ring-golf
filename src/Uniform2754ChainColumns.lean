import Uniform2754PairedLowTrim
import Mathlib.Tactic.Eval

/-! Construct hints for the existing PairedLowRun checkers. Only the six
retention bits at each (x,y,z) are supplied. The generator runs under
eval%, and the kernel still checks the proposed digits against raw
using the original wideTest, coherentCheck and test proofs. -/
namespace Alias29.PairLite.Tape.P1.Compact.ColumnsBuild
open FastRows
set_option maxHeartbeats 4000000

abbrev Hints := List (List Nat) × Nat

def read (h : Hints) : Columns := fun x y z =>
  if z < 9 then field 3744 (((h.1[x]?).getD [])[y]?.getD 0) z else 0

private def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [:n] do
    a := a.push (f i)
  return a

private structure Triple where
  a : Nat
  b : Nat
  c : Nat
  deriving Inhabited

/-- The end recursion has only five possible remaining counts. -/
private def terminalCell (k : Nat) (mark : Bool) (rates : List Nat) : Nat := Id.run do
  if 4 ≤ k then return cellDen <<< (11*rates.length)
  let mut a := cellInt k mark 0
  let mut b := cellInt k mark 1
  let mut c := cellInt k mark 2
  let mut d := cellInt k mark 3
  let mut e := cellDen
  for j in rates.reverse do
    let w := 6*j
    let v := 2048-w
    a := v*a+w*b
    b := v*b+w*c
    c := v*c+w*d
    d := v*d+w*e
    e := e <<< 11
  return a

private def terminal (q : Nat) (wide : Bool) (k x y z : Nat) : Triple :=
  let n := q-k-size x
  let rates := if wide then broadRates (q-k) else endRates n y z
  let divisor := cellDen <<< (11*rates.length)
  let g := if wide then 64*(q-k)*(q-k-1) else mass n y z 1 ^ 2 - mass n y z 2
  ⟨0, roundUp (terminalCell k false rates <<< 192) divisor,
    roundUp ((g*terminalCell k true rates) <<< 192) (divisor <<< 22)⟩

private def unpack (v k sub : Nat) : Triple :=
  let a := digit v 0 k - sub
  ⟨a, max a (digit v 1 k - sub), digit v 2 k - sub⟩

private structure Gains where
  first : Nat
  other : Nat
  deriving Inhabited

/-- The two distinct gain vectors are shared by all (k,d) with k+d=a.
Pack each pair of adjacent lanes in one pass over the source rates. -/
private def vectors (wide localRates : Array Triple) (a : Nat) : Gains := Id.run do
  let s := 365+20*a
  let mut p := 0
  let mut q := 0
  for j in [:a+1] do
    let r := min 4 (a-j)
    for t in [:3] do
      let v := if 6 ≤ j ∨ localRates.isEmpty then wide[j]!
        else localRates[9*j+code r (lift r t)]!
      p := (((p <<< s) + if t=2 then v.b else v.a) <<< s) + v.c
      q := (((q <<< s) + v.b) <<< s) + v.c
  return ⟨p,q⟩

private def cachedGains (q D b : Nat) (C : Columns) (wide : Array Triple)
    (x y : Nat) : Array Gains :=
  let prev := tab 9 fun r => C r x y
  let localRates := tab 54 fun j =>
    let k := j/9
    let r := j%9
    if b=10 then terminal q false k r x y else
    let v := prev[r]!
    if digit v 0 k = 0 then wide[k]! else unpack v k 1
  tab (min q (D+4)+1) (vectors wide localRates)

private structure Matrix where
  stride : Nat
  count : Nat
  divisor : Nat
  plain : Nat
  marked : Nat
  deriving Inhabited

private def matrix (T : Table) (b k d : Nat) : Matrix :=
  ⟨stride k d, nr k d, unit b (k+d), (T k d false).2, (T k d true).2⟩

private def products (m : Matrix) (g : Gains) : Triple :=
  ⟨m.plain*g.first, m.plain*g.other, m.marked*g.other⟩

/-- Extract each e from the same three products, then use independent
lanes of a single integer for the final weighted sum. -/
private def payment (bits : Nat) (m : Matrix) (p : Triple) (e : Nat) :=
  let j := m.count*(e+1)-1
  let get := fun v => roundUp (field m.stride v j) m.divisor
  get p.a + (get p.b <<< bits) + (get p.c <<< (2*bits))

private def rounded (bits divisor w : Nat) :=
  let get := fun f => roundUp (field bits w f) divisor
  get 0 + (get 1 <<< 208) + (get 2 <<< 416)

private def broadOffer (T : Data) (q b bits : Nat) (g : Array Gains) : Nat := Id.run do
  let mut out := 0
  for k in [:q+1] do
    let n := q-k
    let s := (broadMass n 1 1).log2 + 1
    let weights := broadMass n (1 <<< s) 0
    let mut v := 0
    for d in [:n+1] do
      let m := matrix T.broad b k d
      let p := products m g[k+d]!
      v := v + ((field s weights d * payment bits m p 0) <<< (11*(n-d)))
    out := out + (rounded bits (1 <<< (11*n)) v <<< (624*k))
  return out

/-- Split the mass polynomial into small coefficient fields before
multiplication by prices. At each n,y,z these weights serve every x,k
with n = q-k-size x and all three lanes. -/
private def weights (b D n y z : Nat) : Array Nat := Id.run do
  if n < size y+size z then return #[]
  let M := localMass 16 b n y z
  let s := (M 1 1).log2+1
  let R := 1 <<< s
  let low := M (1 <<< (s*(D+1))) (1 <<< (s*D))
  let high := if n < D then 0 else M R R
  let mut w := Array.emptyWithCapacity (D*(D+1)/2 + (n+1-D))
  for d in [:n+1] do
    let scale := den 16 b ^ (n-d)
    if d < D then
      for e in [:d+1] do
        w := w.push (scale * field s low (D*d+e))
    else
      w := w.push (scale * field s high d)
  return w

private structure Cache where
  q : Nat
  b : Nat
  D : Nat
  bits : Nat
  low : Array Matrix
  high : Array (Array Nat)
  coeff : Array (Array Nat)
  wide : Array Triple

private def payRow (a : Cache) (g : Array (Array Gains)) (k n y : Nat) :
    Array Nat := Id.run do
  let mut row := Array.emptyWithCapacity (a.D*(a.D+1)/2 + (n+1-a.D))
  for d in [:n+1] do
    if d < a.D then
      let m := a.low[a.D*k+d]!
      let p := products m g[clipped n d y]![k+d]!
      for e in [:d+1] do
        row := row.push (payment a.bits m p e)
    else
      row := row.push a.high[k]![d]!
  return row

private def row (a : Cache) (g : Array (Array Gains)) (x y keep : Nat) : Nat := Id.run do
  let mut w := 0
  for k in [:6] do
    if (keep &&& (0x1041041041041 <<< k)) != 0 then
      let off := k+size x
      let n := a.q-off
      let values := payRow a g k n y
      let divisor := den 16 a.b ^ n
      for z in [:9] do
        if (keep >>> (6*z+k)) % 2 = 1 then
          let factors := a.coeff[81*off+9*y+z]!
          let mut v := 0
          for j in [:factors.size] do
            v := v + factors[j]! * values[j]!
          let val := rounded a.bits divisor v + 1 + (1 <<< 208) + (1 <<< 416)
          w := w + (val <<< (3744*z+624*k))
  return w

private def plane (a : Cache) (C : Columns) (mask x : Nat) : List Nat :=
  let g := tab 9 (cachedGains a.q a.D a.b C a.wide x)
  (List.range 9).map fun y => row a g x y (field 54 mask (9*x+y))

def build (T : Data) (q D b mask : Nat) (C : Columns) (V : Nat) : Hints :=
  let wide := tab (q+1) fun k => if b=10 then terminal q true k 0 0 0 else unpack V k 0
  let g := tab (q+1) (vectors wide #[])
  let bits := width b q
  let low := tab (6*D) fun i => matrix T.low b (i/D) (i%D)
  let high := tab 6 fun k => tab (q-k+1) fun d =>
    if d < D then 0 else
    let m := matrix T.high b k d
    payment bits m (products m g[k+d]!) 0
  let coeff := tab (81*(min q 9+1)) fun i => weights b D (q-i/81) (i/9%9) (i%9)
  let a : Cache := ⟨q,b,D,bits,low,high,coeff,wide⟩
  let jobs := (List.range 9).map fun x => Task.spawn fun _ => plane a C mask x
  let v := broadOffer T q b bits g
  (jobs.map Task.get,v)

end Alias29.PairLite.Tape.P1.Compact.ColumnsBuild
