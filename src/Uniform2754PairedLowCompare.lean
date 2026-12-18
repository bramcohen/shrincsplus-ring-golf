import Uniform2754PairedLowJoined
namespace Alias29.PairLite.Tape.P1
open FastRows
def ribbon (s n : Nat) := backward s (fun _ => 2^(s-1)-1) n
def coversMatrix (u b k d : Nat) (i : Bool) (A P : Nat) :=
  let s := stride k d
  let n := nr k d
  let U := field s P
  decide (acc U n = A) && decide (rows s n (fun _ => U) 1 = P) &&
  (List.range (d+1)).all (fun e =>
    let F := key registered u b k d e false i (2^s)
    let z := key registered u b k d e false i 1
    let sub := P-F
    decide (z < 2^(s-1) ∧ F ≤ P ∧ (sub &&& ribbon s n) = sub))
end Alias29.PairLite.Tape.P1
