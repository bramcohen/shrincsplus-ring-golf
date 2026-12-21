import Std

namespace Uniform2754.SideEval

structure Row where
  base : Nat
  items : List (Nat × Nat)

def tally (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (x,v)::xs => (if a ≤ x then v else 0) + tally a xs

def Row.read (row : Row) (a : Nat) := row.base + tally a row.items

structure State where
  row : Row
  pending : List (Nat × Row)

def step (left : Nat → Nat) (fee : Nat → Nat → Nat) (gap r : Nat) (s : State) : State :=
  let live := ((r+1,s.row)::s.pending).filter fun u => decide (left u.1 ≤ r+gap)
  let prices := live.map fun u => (left u.1,fee u.1 (u.2.read (r+gap+1)))
  ⟨⟨0,prices⟩,live⟩

def build (left : Nat → Nat) (fee : Nat → Nat → Nat) (gap stop scale : Nat) : Nat → State
  | 0 => ⟨⟨scale,[]⟩,[]⟩
  | n+1 => step left fee gap (stop-(n+1)) (build left fee gap stop scale n)

def evaluate (left : Nat → Nat) (fee : Nat → Nat → Nat) (gap stop scale : Nat) :=
  (build left fee gap stop scale stop).row.read 0

end Uniform2754.SideEval
