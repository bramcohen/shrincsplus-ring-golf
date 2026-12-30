import Alias29ContactsPairGatherCell
import Mathlib.Tactic.Eval
namespace Alias29.PairLite

abbrev TagTriple := Nat × Nat × Nat
abbrev TagQuad := TagTriple × TagTriple × TagTriple × TagTriple

def gatherData (u b e l : Nat) : TagQuad :=
  let t := fun i o =>
    let f := get u b e l i o
    (f 0, f 1, f 2)
  (t false false, t false true, t true false, t true true)

def gatherRead (p : TagQuad) (i o : Bool) :=
  let t := if i then (if o then p.2.2.2 else p.2.2.1) else (if o then p.2.1 else p.1)
  trio t.1 t.2.1 t.2.2

end Alias29.PairLite
