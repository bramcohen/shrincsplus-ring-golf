import Uniform2754OrderedGapIndex
namespace Alias29.PairLite.Replay

def dot (bits stride x : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.add (dot bits stride x f j)
      (Nat.mul (Nat.land (Nat.shiftRight x (Nat.mul stride j)) (Nat.sub (Nat.shiftLeft 1 bits) 1))
        (f j))

def pack (bits : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.add (pack bits f j) (Nat.shiftLeft (f j) (Nat.mul bits j))

def stateWord (s v : Nat) (T : Nat → Nat) := dot 104 104 v T s

def headRow (s m z : Nat) (T : Nat → Nat) :=
  Nat.shiftLeft (pack (Nat.mul 256 s) T m) (Nat.mul 256 z)

def reduce (s x : Nat) :=
  Nat.shiftRight (Nat.mul x (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 s)) 1)
    (Nat.sub (Nat.shiftLeft 1 256) 1))) (Nat.mul 256 (Nat.sub s 1))

def send (s m x : Nat) (K : Nat → Nat) := dot 192 (Nat.mul 256 s) (reduce s x) K m

def finish (s m x : Nat) (H : Nat → Nat) := dot (Nat.mul 256 s) (Nat.mul 256 s) x H m

def pairRow (s m p : Nat) (H : Nat → Nat → Nat → Nat) :=
  Nat.shiftLeft (Nat.add (pack 256 (H 0 p) (m-p))
    (Nat.shiftLeft (pack 256 (H 1 p) (m-p)) (Nat.mul 256 (s+m-1)))) (Nat.mul 256 p)

end Alias29.PairLite.Replay
