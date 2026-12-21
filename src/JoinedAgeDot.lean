import Init

/-! Integer arithmetic for one arrival count of the joined replay. -/
namespace JoinedAge

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n

/-- Each field holds one outgoing count, bit and tag. -/
def pack (bits size : Nat) (f : Nat → Nat) :=
  sumN (fun j => f j <<< (bits*j)) size

def reversePack (bits size : Nat) (f : Nat → Nat) :=
  sumN (fun j => f j <<< (bits*(size-1-j))) size

/-- Extract the coefficient where the two field indices agree. -/
def readDot (bits size x y : Nat) :=
  ((x*y) >>> (bits*(size-1))) % (2^bits)

/-- A block receives one packed matrix row per early/late split, a scalar
    arrival coefficient per split, and a common reversed continuation. -/
def block (bits size splits : Nat) (coeff rows : Nat → Nat) (rev : Nat) :=
  readDot bits size (sumN (fun e => coeff e * rows e) splits) rev

end JoinedAge
