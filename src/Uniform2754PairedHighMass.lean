import Mathlib.Tactic.Eval
import Uniform2754PairedHighTailCap
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
open FastRows
set_option maxHeartbeats 420000000
set_option maxRecDepth 83000
def term (t d : Nat) (i : Bool) (e : Nat) :=
  2 * (Bare.claim t d e false 1 i 0 +
       Bare.claim t d e false 1 i 1 + Bare.claim t d e false 1 i 2)
def base (t d : Nat) (i : Bool) := acc (term t d i) (d+1)
private def buildPacked (t : Nat) (i : Bool) : Nat :=
  (List.range 32).foldl (fun acc j => acc + base t (13 + j) i * 2^(416 * j)) 0
private def p0f : Nat := eval% buildPacked 0 false
private def p0t : Nat := eval% buildPacked 0 true
private def p1f : Nat := eval% buildPacked 1 false
private def p2f : Nat := eval% buildPacked 2 false
private def p3f : Nat := eval% buildPacked 3 false
def packed (t : Nat) (i : Bool) : Nat :=
  match t, i with
  | 0, false => p0f
  | 0, true => p0t
  | 1, false => p1f
  | 2, false => p2f
  | 3, false => p3f
  | _, _ => 0
def readBase (t d : Nat) (i : Bool) := (packed t i >>> (416*(d-13))) % 2^416
def test (t : Nat) (i : Bool) := (List.range 32).all fun j =>
  decide (readBase t (13+j) i = base t (13+j) i)
def mass (u b k d : Nat) (i : Bool) :=
  if 13 ≤ d ∧ d ≤ 44 ∧ starts u b < 4 then
    (radix b^(k+d+1)*16^k)*readBase (starts u b) d i
  else capital registered u b k d false i
def upperFast (u b : Nat) (B : Rates) (f k d : Nat) :=
  let g := reducedGain B f
  roundUp (mass u b k d (decide (f=2)) * canon (k+d) (fun s => acc (flat g) ((s+1)*6))) (unit b (k+d))
def quick (u b : Nat) (B : Rates) (f k d : Nat) :=
  if d < 13 then arrival u b B f k d else upperFast u b B f k d
def checkFast (u b : Nat) (B : Rates) (A : Arrivals) (k f lo n : Nat) :=
  (List.range n).all fun j => decide (quick u b B f k (lo+j) ≤ A f k (lo+j))
#print axioms checkFast
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass
