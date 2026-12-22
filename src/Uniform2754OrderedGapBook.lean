import Uniform2754OrderedGapDiagonal
import Uniform2754OrderedGapShortLite

namespace Alias29.PairLite.Book

def accumulate (p t : Nat) (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (accumulate p t f i)
      (Nat.mul (choose p i) (f i (Nat.add (Nat.sub p i) t)))

def scale (b k p t : Nat) :=
  32^p * 16^t * (4*(16*FastRows.radix b)^(k+p+t+1))

def rounded (v d : Nat) := Nat.div (Nat.sub (Nat.add v d) 1) d

def price (b k p t : Nat) (f : Nat → Nat → Nat) :=
  rounded (Nat.shiftLeft (accumulate p t f (p+1)) 61) (scale b k p t)

def whole (u b k p t : Nat) (i out hit : Bool) (s : Nat) :=
  price b k p t (fun x y => Oriented.full u b k x y i out hit s)

def endAt (u b c k p t : Nat) (i : Bool) :=
  price b k p t (fun x y => Short.total u b c k x y i)

end Alias29.PairLite.Book
