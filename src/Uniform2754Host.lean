import Uniform2754Suffix
import ShrinkLoadCache2752
import Lean
namespace Alias29.Integer.Recover
namespace Suggest
open Lean Elab Term
/-- Produce candidate checkpoint data. Every entry requires a separate kernel check. -/
def keys (q j : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let lim := min 10 q
  for tz in [:if j≥3 then 2 else 1] do
    for ty in [:if j≥2 then 2 else 1] do
      for tx in [:if j≥1 then 2 else 1] do
        for z in [tz:if j≥3 then lim+1 else 1] do
          for y in [ty:if j≥2 then lim+1-z else 1] do
            for x in [tx:if j≥1 then lim+1-z-y else 1] do
              for k in [:lim+1-z-y-x] do
                out := out.push (tagKey k x y z tx ty tz)
  return out
instance : Inhabited Tree := ⟨.leaf 0 0⟩
partial def build (f : Nat → Nat) (ks : Array Nat) (lo hi : Nat) : Tree :=
  if hi ≤ lo+1 then .leaf ks[lo]! (f ks[lo]!)
  else
    let m := (lo+hi)/2
    .split ks[m]! (build f ks lo m) (build f ks m hi)
def make (f : Nat → Nat) (ks : Array Nat) := build f ks 0 ks.size
structure Item where
  a : Nat
  c : Nat
  g : Nat
  extra : Nat
  m : Nat
  deriving Inhabited
def cells (b s k a c : Nat) := (Array.range (k+a+c+1)).map fun i =>
  if k+a+c≥7 ∨ k=0 ∨ i=0 then Item.mk 0 0 0 0 (scalar b s k a c i)
  else
    let p := row b s 0 k a c i
    Item.mk p (row b s 2 k a c i-p) (mass b s k a c i) (excess b s k a c i) 0
def rows (u q j : Nat) := (Array.range (min 10 q + 1)).map fun k =>
  (Array.range (min 6 (q-k)+1)).map fun a =>
  (Array.range (min (6-a) (q-k-a)+1)).map fun c =>
    if blocked (start u j) a c || k+a+c≥11 then #[] else cells (shape j) (start u j) k a c
abbrev Rows := Array (Array (Array (Array Item)))
def quickEdge (I : Item) (j k a c i p : Nat) (f : Nat → Nat) : Triple :=
  let w := f 0
  let val := w%B
  if k+a+c≥7 ∨ k=0 ∨ i=0 then ⟨ceil (I.m*p*val) S,0,0⟩
  else
    let A := I.a
    let C := I.c
    let G := I.g
    let m := ceil (I.extra * p * val) S
    let n := 18-a-c
    let v := padded w
    if C=0 then ⟨m,p*G*val,p*lane (n+1) (A*B+C) v⟩
    else
      let other := f (if j<10 then 1 else 0)
      let M := summ (fun r => (C >>> (W*r)) % B) 12
      ⟨m,p*(G-M)*val+ceil (p*M*(other%B)) 2,
        p*lane n A v+ceil p 2*lane (n+1) C (padded other)⟩
def quickGroup (T : Rows) (j b s k a c x y tx ty q p D : Nat) (U F : Nat → Nat) : Triple :=
  let t := k+a+c
  let rem := min y (q-t-x)
  let tz := min ty rem
  let d := D^(a+c)
  if t+x+rem≥11 then ⟨ceil (p*plainTail b s k a c U) d*2^(2*tx+tz),0,0⟩
  else
    let m := ceil (p*S) (d*divisor b k a c)
    total3 (fun i => quickEdge (((T[k]!)[a]!)[c]!)[i]! j k a c i m (fun h => F (tagKey i (t-i) x rem h tx tz))) (t+1)
def quickStep (T : Rows) (cost : Array Nat) (u q j k x y z tx ty tz : Nat) (U F : Nat → Nat)
    (cache : ShrinkLoad2752.Cache := #[]) :=
  let D := den u j
  let s := start u j
  let n := q-k-x-y-z
  let coefficient := ShrinkLoad2752.reader cache u q j (k+x) y z ty tz
  let busy := cost[k]!*2^(3*tx+2*ty+tz)
  let t := total3 (fun c => total3 (fun a =>
    let p := coefficient a c
    if p=0 ∨ blocked s a c then ⟨0,0,0⟩ else
    quickGroup T j (shape j) s k a c x y tx ty q p D U F)
      (if s≥2 then 1 else min (6-c) (min (n+z) (q-k-x-c))+1))
      (if s=4 then 1 else min 6 (q-k-x)+1)
  finish ⟨busy+t.flat,t.zero,t.many⟩
def eval (u q : Nat) (small : Bool) : List Tree := Id.run do
  let cache := ShrinkLoad2752.buildCache u q
  let mut U := fun k => uniform u q 0 k
  let mut F := stopAt q
  let mut res := []
  for d in [:11] do
    if !small then
      let a := make U (Array.range (q+1))
      res := a :: res
      U := a.read (fun _ => 0)
    let j := 10-d
    if j<10 then
      let r := make F (keys q (j+1))
      res := r :: res
      F := r.read (fun _ => 0)
    if j=0 then break
    let T := rows u q j
    let cost := (Array.range (min 10 q+1)).map fun k => rare u q j k U
    F := unfoldKey fun k x y z tx ty tz => quickStep T cost u q j k x y z tx ty tz U F cache
    U := fun k => broad u q j k U
  return res.reverse
def expr : Tree → Expr
  | .leaf k v => mkApp2 (Lean.mkConst ``Tree.leaf) (mkRawNatLit k) (mkRawNatLit v)
  | .split i l r => mkApp3 (Lean.mkConst ``Tree.split) (mkRawNatLit i) (expr l) (expr r)
elab "earlyTables" u:num q:num : term => do
  let data := eval u.getNat q.getNat (q.getNat<7)
  let T := Lean.mkConst ``Tree
  return data.foldr (fun t r => mkApp3 (Lean.mkConst ``List.cons [.zero]) T (expr t) r)
    (mkApp (Lean.mkConst ``List.nil [.zero]) T)
end Suggest
def uncached (u q d : Nat) (U F : Nat → Nat) :=
  fastAt (firstWidth u (10-d)) q (10-d) (memo U) (memo F)
theorem phaseNext (u q d : Nat) (U F : Nat → Nat)
    (h : U = uniform (firstWidth u (11-d)) q d) (p : F = phase (firstWidth u (11-d)) q d) :
    uncached u q d U F = phase u q (d+1) := by rw [h,p,phase];rfl
def runWith (u q r : Nat) (U F : Nat → Nat) :=
  summ (fun k => choose q k*(u-1)^(q-k)*
    (((if k≥11 then merge (U k) else memo F k) >>> (W*r)) % B)) (q+1)
theorem finishWith (u q r : Nat) (U F : Nat → Nat)
    (h : U = uniform u q 11) (p : F = phase u q 11) :
    finishAt u q r = runWith u q r U F := by rw [h,p];rfl
#print axioms finishWith
def fetch : List Tree → Nat → Tree
  | [],_ => .leaf 0 0
  | h::_,0 => h
  | _::t,k+1 => fetch t k
end Alias29.Integer.Recover
