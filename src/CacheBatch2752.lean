import Alias29FastRows
import Mathlib.Tactic.Eval
namespace CacheBatch2752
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

def charges (b : Nat) (table : Array Nat) : Array Int := Id.run do
  let n := cap b + 2
  let mut a := table.map fun v => (multi b v : Int)
  for axis in [:4] do
    let stride := n^axis
    for i in [:n^4] do
      if i / stride % n + 1 < n then
        let val := a[i]! - a[i+stride]!
        a := a.set! i val
  return a

def central (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt table b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then cnt table b x n n n * (4 * v^0) else 0) + (
  (if n ≤ z then cnt table b x y n n * (2 * v^0) else 0) + (
  (if n ≤ w then cnt table b x y z n * (1 * v^0) else 0) + (
  cnt table b x y z w * (1 * v^1) + (
  0)))))

def front00 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b x n n n * (0 * v^0) + (
  (if n ≤ y then cnt table b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then cnt table b n y n n * (4 * v^0) else 0) + (
  (if n ≤ w then cnt table b n y z n * (2 * v^0) else 0) + (
  cnt table b n y z w * (2 * v^1) + (
  (if n ≤ y then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n y n n * (0 * v^0) + (
  (if n ≤ z then cnt table b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt table b n n z n * (4 * v^0) else 0) + (
  cnt table b n n z w * (4 * v^1) + (
  0)))))))))))

def front02 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b x n n n * (32 * v^0) + (
  (if n ≤ y then cnt table b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then cnt table b n y n n * (4 * v^0) else 0) + (
  (if n ≤ w then cnt table b n y z n * (2 * v^0) else 0) + (
  cnt table b n y z w * (2 * v^1) + (
  (if n ≤ y then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt table b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt table b n n z n * (4 * v^0) else 0) + (
  cnt table b n n z w * (4 * v^1) + (
  0)))))))))))

def front10 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n y n n * (0 * v^0) + (
  (if n ≤ z then cnt table b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt table b n n z n * (4 * v^0) else 0) + (
  cnt table b n n z w * (4 * v^1) + (
  0)))))

def front12 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt table b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt table b n n z n * (4 * v^0) else 0) + (
  cnt table b n n z w * (4 * v^1) + (
  0)))))

def front20 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front22 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front30 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front32 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front40 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front42 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def front (table : Array Nat) (start m : Nat) := match start,m with
  | 0,0 => front00 table
  | 0,2 => front02 table
  | 1,0 => front10 table
  | 1,2 => front12 table
  | 2,0 => front20 table
  | 2,2 => front22 table
  | 3,0 => front30 table
  | 3,2 => front32 table
  | 4,0 => front40 table
  | 4,2 => front42 table
  | _,_ => fun _ _ _ _ _ _ => 0
def back00 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n z n * (0 * v^0) + (
  (if n ≤ w then cnt table b n n n n * (8 * v^0) else 0) + (
  cnt table b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (0 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))))))

def back02 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt table b n n n n * (8 * v^0) else 0) + (
  cnt table b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (32 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))))))

def back10 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n z n * (0 * v^0) + (
  (if n ≤ w then cnt table b n n n n * (8 * v^0) else 0) + (
  cnt table b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (0 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))))))

def back12 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt table b n n n n * (8 * v^0) else 0) + (
  cnt table b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (32 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))))))

def back20 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n z n * (0 * v^0) + (
  (if n ≤ w then cnt table b n n n n * (8 * v^0) else 0) + (
  cnt table b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (0 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))))))

def back22 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt table b n n n n * (8 * v^0) else 0) + (
  cnt table b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (32 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))))))

def back30 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (0 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))

def back32 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt table b n n n n * (16 * v^0) else 0) + (
  cnt table b n n n w * (32 * v^0) + (
  cnt table b n n n n * (16 * v^1) + (
  0)))

def back40 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def back42 (table : Array Nat) (b v x y z w : Nat) :=
  let n := cap b+1
  0

def back (table : Array Nat) (start m : Nat) := match start,m with
  | 0,0 => back00 table
  | 0,2 => back02 table
  | 1,0 => back10 table
  | 1,2 => back12 table
  | 2,0 => back20 table
  | 2,2 => back22 table
  | 3,0 => back30 table
  | 3,2 => back32 table
  | 4,0 => back40 table
  | 4,2 => back42 table
  | _,_ => fun _ _ _ _ _ _ => 0

def batch (b s m : Nat) (args : List (Nat × Nat × Nat)) : List Nat := Id.run do
  let table := grid b
  let pay := charges b table
  let n := cap b + 2
  let v := base^12
  let params := args.toArray
  let mut sums := Array.replicate params.size (0 : Int)
  for i in [:n^4] do
    let d := pay[i]!
    if d != 0 then
      let x := i%n
      let y := i/n%n
      let z := i/n/n%n
      let w := i/n/n/n
      let l := central table b v x y z w
      let f := front table s m b v x y z w
      let r := back table s m b v x y z w
      for j in [:params.size] do
        let (k,a,c) := params[j]!
        let val := sums[j]! + d * ((l^k * f^a * r^c : Nat) : Int)
        sums := sums.set! j val
  return sums.toList.map Int.toNat

end CacheBatch2752
