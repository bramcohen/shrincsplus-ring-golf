import LateDirectMidRun

namespace Uniform2754.LateProduct.Fast.Bank.Run

abbrev Gains := Bool → Nat → Nat → Nat

def pair (B R : Nat) (v : Bool → Nat) := min B (v false) + R*v true

def inner (T : Table) (B R f k : Nat) (G : Nat → Gains) (d e : Nat) :=
  arg e fun r => arg (d-r) fun t =>
    pair B R fun i => product T f k r t i (G d)

def subtotal (T : Table) (f k d : Nat) (Q : Bool → Nat → Nat) (i : Bool) :=
  let a := fun o => slice T (pool f k d i o) (k+d+1) (Q o)
  a true + a false

def outer (T : Table) (B R f k : Nat) (Q : Nat → Bool → Nat → Nat) (d : Nat) :=
  pair B R (subtotal T f k d (Q d))

end Uniform2754.LateProduct.Fast.Bank.Run
