import Uniform2754ChainWarmProofTraceStreamProposal
import Uniform2754ChainWarmProofTraceStreamSupport

namespace WarmCore.Intake.Light.Stream.Proposal
open Lean Token
set_option exponentiation.threshold 65536

/-- Read a predecessor table directly from the proposal literal. The dependent
    verifier only consumes the table after checking all rows against the rank. -/
partial def listData (a : Expr) : List Expr :=
  if a.isAppOfArity ``List.cons 3 then a.appFn!.appArg! :: listData a.appArg!
  else []

def oldGrid (e : Expr) : Grid :=
  (listData e.appArg!).map fun row =>
    (listData row).map fun t => (listData t).map fun u =>
      (listData u).map fun v => match (if v.isAppOfArity ``OfNat.ofNat 3 then v.appFn!.appArg! else v) with
        | .lit (.natVal x) => x
        | _ => 0

def nextData (s : Setup) (n : Nat) (w : Occupancy) : Data :=
  let (a,b) := Setup.age s.u n
  let ac := memo s.q fun l i g F G =>
    if gone n i g then 0 else Sparse.fold w s.q a b large l i g F G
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
    if gone n i g then 0 else
    let y := dot l (entries v l i g F G) fun j t => tab[l]![j]![t]!
    if y = 0 then 0 else Packet.fee l y

def stageGrid (u q e t k : Nat) (prev : Grid) : Grid :=
  let f := if u = 16 then Cube16B1.data else
    if u = 32 then Cube32B1.data else Cube64B1.data
  let s : Setup := ⟨u, q, e, t, f, Cube16B7.data⟩
  let w := if k = 0 then s.state 0 else
    let prevData := memo s.q (retrieve prev)
    clip s.late (fromData s.q prevData)
  display s.q (fromData s.q (nextData s k w))

end WarmCore.Intake.Light.Stream.Proposal
