import Uniform2754ChainWarmProofTraceStream
import Uniform2754ChainWarmProofTraceCube16B1
import Uniform2754ChainWarmProofTraceCube32B1
import Uniform2754ChainWarmProofTraceCube64B1
import Uniform2754ChainWarmProofTraceCube16B7
import Lean.Elab.Term
import Lean.Meta.AppBuilder

/- These tables are proposals. Each nontrivial use is checked against the original
   rank by Stream.scan, which covers zero proposals and omitted padding as well. -/
namespace WarmCore.Intake.Light.Stream.Proposal
open Token
set_option exponentiation.threshold 65536

abbrev Data := Array Nat
def fromData (q : Nat) (data : Data) : Bank := fun l i g F G =>
  let side := q+1
  let ix := (((l * side + i) * side + g)*2 + F)*2 + G
  data[ix]?.getD 0

def memo (q : Nat) (r : Bank) : Data := Id.run do
  let side := q+1
  let ix := fun l i g F G : Nat => (((l * side + i) * side + g)*2 + F)*2 + G
  let mut data := Array.replicate (10*side*side*4) 0
  for l in [:min 10 side] do
    for i in [:q-l+1] do
      for g in [:q-l-i+1] do
        for F in [:min i 1+1] do
          for G in [:min g 1+1] do
            data := data.set! (ix l i g F G) (r l i g F G)
  return data

def compute (s : Setup) (n : Nat) (w : Occupancy) : Data :=
  let (a,b) := Setup.age s.u n
  let ac := memo s.q (foldAge w s.q a b large)
  let v : Samples := fun k i g F G m =>
    let val := fromData s.q ac k i g F G
    if val = 0 then 0 else
    let d := a^(s.q-(k+i+g))
    (Bits.part 1024 val m + (d-1))/d
  let mat := (List.range 10).map fun l =>
    ((List.range (l+1)).map fun j =>
      ((List.range (j+1)).map fun t => pairs (s.stage n) l j t).toArray).toArray
  let tab := mat.toArray
  memo s.q fun l i g F G =>
    let y := dot l (entries v l i g F G) fun j t => tab[l]![j]![t]!
    if y = 0 then 0 else Packet.fee l y

def build (s : Setup) : Nat → Data
  | 0 => compute s 0 (s.state 0)
  | k+1 => compute s (k+1) (clip s.late (fromData s.q (build s k)))

abbrev Grid := List (List (List (List Nat)))
def fetch {α : Type} (z : α) : List α → Nat → α
  | [], _ => z
  | a :: _, 0 => a
  | _ :: as, n+1 => fetch z as n

def retrieve (a : Grid) : Bank := fun l i g F G =>
  fetch 0 (fetch [] (fetch [] (fetch [] a l) i) g) (F*2+G)

def shorten {α : Type} [BEq α] (z : α) (xs : List α) : List α :=
  (xs.reverse.dropWhile (· == z)).reverse

def display (q : Nat) (r : Bank) : Grid :=
  (List.range 10).map fun l =>
    shorten [] ((List.range (q-l+1)).map fun i =>
      shorten [] ((List.range (q-l-i+1)).map fun g =>
        shorten 0 ((List.range 4).map fun a => r l i g (a/2) (a%2))))

open Lean
def listType (t : Expr) := mkApp (mkConst ``List [.zero]) t
def literal (a : Grid) : MetaM Expr := do
  let n := mkConst ``Nat
  let t := listType n
  let s := listType t
  let rows ← a.mapM fun row => do
    let bs ← row.mapM fun b => do
      let cs ← b.mapM fun c => Meta.mkListLit n (c.map mkNatLit)
      Meta.mkListLit t cs
    Meta.mkListLit s bs
  return mkApp (mkConst ``retrieve) (← Meta.mkListLit (listType s) rows)

elab "warmCache " u:num q:num e:num t:num k:num : term => do
  let f := if u.getNat = 16 then Cube16B1.data else
    if u.getNat = 32 then Cube32B1.data else Cube64B1.data
  let s : Setup := ⟨u.getNat,q.getNat,e.getNat,t.getNat,f,Cube16B7.data⟩
  literal (display s.q (fromData s.q (build s k.getNat)))
