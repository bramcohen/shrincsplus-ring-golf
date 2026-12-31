import Alias29FastRows
import Mathlib.Tactic.Eval
namespace CacheSliceWeights2752
open Alias29.FastRows (cap radix lookup multi base)
open Alias29.Alphabet (word digit)
set_option autoImplicit false
set_option linter.unusedVariables false

def index (n x y z w : Nat) := x + n*(y+n*(z+n*w))

def grid (b : Nat) : Array Nat := Id.run do
  let n := cap b + 2
  let mut a := Array.replicate (n^4) 0
  for j in [:radix b] do
    let v := word (lookup b) j
    let ix := index n (digit v 0+1) (digit v 1+1) (digit v 2+1) (digit v 3+1)
    let hit := a[ix]! + 1
    a := a.set! ix hit
  for axis in [:4] do
    let stride := n^axis
    for i in [stride:n^4] do
      if i / stride % n != 0 then
        let val := a[i]! + a[i-stride]!
        a := a.set! i val
  return a

def cnt (table : Array Nat) (b x y z w : Nat) :=
  table[index (cap b+2) x y z w]!

def charges (marked : Bool) (b : Nat) (table : Array Nat) : Array Int := Id.run do
  let n := cap b + 2
  let mut a := table.map fun v => Int.ofNat (if marked then v else multi b v)
  for axis in [:4] do
    let stride := n^axis
    for i in [:n^4] do
      if i / stride % n + 1 < n then
        let val := a[i]! - a[i+stride]!
        a := a.set! i val
  return a

theorem split_term (x tail : Nat) (h : x < 4096) :
    (x + 4096*tail) % 4096 = x ∧ (x + 4096*tail) / 4096 = tail := by omega
#print axioms split_term

private def factor (table : Array Nat) (b width x y z w form : Nat) : Nat := Id.run do
  let n := cap b + 1
  let a := #[n, x, y, z, w]
  let mut v := 0
  let mut digits := form
  for _ in [:11] do
    if digits == 0 then break
    let t := digits % 4096 - 1
    digits := digits / 4096
    if a[(t / 16) % 8]! == n then
      let u := cnt table b (if t.testBit 0 then n else x)
        (if t.testBit 1 then n else y) (if t.testBit 2 then n else z) (if t.testBit 3 then n else w)
      v := v + (u <<< ((t / 128) % 8 + width*(t/1024)))
  return v

def powers (p : Nat) : List Nat :=
  let s := p/5%5
  (List.range 7).flatMap fun k =>
    (List.range (7-k)).flatMap fun a =>
      (List.range (7-k-a)).filterMap fun c =>
        if (if p%5 == 4 then k == 0 && a > 0 else k > 0) &&
            (s < 2 || a == 0) && (s < 4 || c == 0) then some (49*k+7*a+c)
        else none

def link (xs : List Nat) (u : Nat) : Nat × Nat :=
  let (r, j) := if u%7 != 0 then (u-1, 2) else
    if u%49 != 0 then (u-7, 1) else (u-49, 0)
  (if r == 0 then 0 else xs.idxOf r + 1, j)

def evaluate (p : Nat) (forms : Nat × Nat × Nat) : List (Nat × Nat) := Id.run do
  let xs := powers p
  let links := (xs.map (link xs)).toArray
  let b := p / 25 % 11
  let marked := decide (275 ≤ p)
  let width := if marked then 136 else 1632
  let table := grid b
  let pay := charges marked b table
  let n := cap b + 2
  let mut sums := Array.replicate links.size (0 : Int)
  for i in [:n^4] do
    let d := pay[i]!
    if d != 0 then
      let f := factor table b width (i%n) (i/n%n) (i/n/n%n) (i/n/n/n)
      let weights := #[f forms.1, f forms.2.1, f forms.2.2]
      let mut vals := #[d]
      for j in [:links.size] do
        let (r,t) := links[j]!
        let v := vals[r]! * Int.ofNat weights[t]!
        vals := vals.push v
        sums := sums.set! j (sums[j]! + v)
  return (xs.zip sums.toList).filterMap fun (u,v) =>
    if u%49 != 0 || (p < 275 && p%5 != 0) then some (343*p+u, v.toNat) else none

end CacheSliceWeights2752
