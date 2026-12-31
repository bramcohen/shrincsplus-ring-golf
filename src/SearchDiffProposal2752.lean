import Mathlib.Tactic.Eval
namespace SearchDiffProposal2752
set_option autoImplicit false

def up (a b : Nat) := a*b/2^64+1

def points (r C : Nat) (A B : List Nat) : List (Nat × Nat) := Id.run do
  let a := A.toArray
  let b := B.toArray
  let mut x := up r r
  let mut out : List (Nat × Nat) := []
  for i in [2:2*C+1] do
    let j := i/2
    out := ((i-j)*j, up (up x a[i-j]!) b[j]!) :: out
    x := up x r
  return out.reverse

def level (z b C n : Nat) (A B seed : List Nat) : List Nat := Id.run do
  let g := points z C A B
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
      let limit := x+x/8+16*c+(match b with | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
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

end SearchDiffProposal2752
