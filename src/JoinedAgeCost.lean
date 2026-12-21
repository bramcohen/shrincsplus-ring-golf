import JoinedAgeDot
import Uniform2754LightCost

namespace JoinedAge

/-- The count is the fastest varying coordinate, followed by tag and bit. -/
def mode (c : Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat) (n e j : Nat) :=
  W e (n-e) (j%(c+1)) (j/(c+1)/4) (j/(c+1)%4)

def continuation (c : Nat) (F : Nat → Nat → Nat → Nat) (j : Nat) :=
  let s := j%(c+1)
  F (j/(c+1)/4) s (if s = c then 0 else j/(c+1)%4)

def arrival (q n : Nat) (M : Nat → Nat) (e : Nat) := M (e + (q+1)*(n-e))

/-- One call per new-contact count. The supplied rows and reversed continuation
    can be shared between all windows with the same corresponding data. -/
def packedCost (bits D R q k x n : Nat) (M rows : Nat → Nat) (rev : Nat) :=
  if k + x + n ≤ q then
    D^(q-n) * R^(q-(k+n)) *
      block bits ((k+n+1)*8) (n+1) (arrival q n M) rows rev
  else 0

end JoinedAge
