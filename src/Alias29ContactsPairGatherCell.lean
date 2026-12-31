import Alias29ContactsPairGather
namespace Alias29.PairLite
def get (u b e l : Nat) (i o : Bool) (a : Nat) :=
  matrix u b e l (2^160) (2^1120) (6-e-l) i o a
def trio (p q r : Nat) (a : Nat) := if a=0 then p else if a=1 then q else r
def agrees (u b e l : Nat) (i o : Bool) (f : Nat → Nat) :=
  get u b e l i o 0 = f 0 ∧ get u b e l i o 1 = f 1 ∧ get u b e l i o 2 = f 2
instance (u b e l : Nat) (i o : Bool) (f : Nat → Nat) : Decidable (agrees u b e l i o f) := by
  unfold agrees;infer_instance
end Alias29.PairLite
-- probe orig032 1231
