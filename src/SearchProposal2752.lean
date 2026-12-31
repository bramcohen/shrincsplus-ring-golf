import Mathlib.Tactic.Eval
namespace SearchProposal2752
set_option autoImplicit false

def z : Nat := 18446798701602677395
def up (a b : Nat) := a*b/2^64+1

def points (r C : Nat) (A : List Nat) : List (Nat × Nat) := Id.run do
  let a := A.toArray
  let mut x := up r r
  let mut out : List (Nat × Nat) := []
  for i in [2:2*C+1] do
    let j := i/2
    out := ((i-j)*j, up (up x a[i-j]!) a[j]!) :: out
    x := up x r
  return out.reverse

def zeroRow (C n : Nat) (A : List Nat) : List Nat := Id.run do
  let r := up (up (2^64) (2^64)) z
  let r := up r r
  let r := up r r
  let g := points (up r r) C A
  let last := (g.getLast?.getD (0,0)).2
  let mut v := 2^64
  let mut out := [v]
  for i in [1:n+1] do
    let hit := g.find? fun p => decide (i ≤ p.1)
    v := max v (hit.getD (0,last)).2
    out := v :: out
  return out.reverse

def owners (half cap : Nat) :=
  zeroRow half cap (zeroRow 5 half (List.replicate 6 (2^64)))

def level (b C n : Nat) (A seed : List Nat) : List Nat := Id.run do
  let g := points z C A
  let last := (g.getLast?.getD (0,0)).2
  let mut h : List (Nat × Nat) := []
  let mut ix := 2
  let mut startAt := 2
  for p in g do
    if ix == startAt then
      h := p :: h
      startAt := ix+1+ix/48
    ix := ix+1
  h := h.reverse
  let c := 2^b
  let W := 2^32
  let mut v := 2^64
  let mut t := 1
  let mut out : List Nat := []
  for i in [:n] do
    if i < seed.length then
      v := seed.getD i 0
    else
      let x := (t-1)*c
      let limit := x+x/8+16*c+(if b == 4 then 2026 else 0)
      h := h.dropWhile fun p => decide (p.1 ≤ limit)
      let pc := (h.head?.getD (2^64,0)).1
      let l := g.dropWhile fun p => decide (p.1 ≤ x)
      let mut q := W
      let mut r := 0
      for (p,a) in (l.takeWhile fun p => decide (p.1 < pc)) ++ h do
        let y := p*(c-1)
        let u := min q (y*W/(y+(p-x)^2)+1)
        r := r+a*(q-u)
        q := u
      v := max v ((r+q*last+W-1)/W)
    out := v :: out
    t := t+max 1 (t/200)
  return out.reverse

end SearchProposal2752
