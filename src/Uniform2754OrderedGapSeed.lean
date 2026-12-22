import Uniform2754OrderedGapBook

namespace Alias29.PairLite.Replay

def initial (u n cut k : Nat) :=
  Book.rounded (Nat.mul (Nat.mul (choose n k) ((u-1)^(n-k)))
    (if k ≤ cut then 2^102 else 2^124)) (u^n)

def first (p : Nat) := if p=0 then 2^68 else 0

def next (D h : Nat) (A : Nat → Nat) : Nat → Nat
  | 0 => A 0
  | p+1 => Nat.add (A (p+1)) (Book.rounded (Nat.mul (A p) (Nat.mul 32 h)) D)

def extend (D h : Nat) (A : Nat → Nat) : Nat → Nat → Nat
  | 0 => A
  | i+1 => next D h (extend D h A i)

def heads (D h l n z a : Nat) :=
  extend D (4*l) (extend D l (extend D h first n) z) a

end Alias29.PairLite.Replay
