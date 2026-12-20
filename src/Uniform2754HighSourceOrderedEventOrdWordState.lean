import Uniform2754HighSourceOrderedEventOrdForestCheck

/-! Integer checks for the three-bit window. At date t the state (a,b,c)
records bits t-2, t-1 and t. The backward table ignores a. The forward
table takes a maximum over the missing oldest bit after combining parents. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP

structure Packed where
  index : Nat
  small : Nat
  large : Nat

def Packed.read (row : Packed) (large : Bool) (i : Nat) :=
  let j := (row.index >>> (8*i)) % 256
  ((if large then row.large else row.small) >>> (72*j)) % 4722366482869645213696

structure Data where
  pot : Nat → Bool → Bool → Nat → Nat
  mass : Nat → Bool → Bool → Bool → Nat → Nat
  pp : Nat → Nat
  hit : Nat → Nat
  partner : Nat → Nat
  kap : Nat → Nat

def root (b : Bool) := if b then 2048 else 1
def child (c : Bool) (i j : Nat) := (2*i+j+2049-c.toNat)%2049
def par (b : Bool) (i j : Nat) := ((i+b.toNat+2049-j)*1025)%2049
def side (b : Bool) (i : Nat) :=
  i == (root b + 1024)%2049 || i == (root b + 1025)%2049
def src (a b : Bool) (i : Nat) :=
  (if par b i 0 == root a then D else 0) + (if par b i 1 == root a then D else 0)

def X (a b : Bool) := (2*(2049-child b (root a) 1))%2049
def T (b : Bool) := (2*(2049-root b))%2049

/-- The extreme prefixes of length seven ending in a,b suffice to
cover the whole interval of reachable offsets for these last two bits. -/
def seed (a b : Bool) (i : Nat) :=
  let j := 2*a.toNat+b.toNat
  if i != 0 && i != root b && (i+j < 128 || 2049 ≤ i+124+j) then D else 0

namespace Data
variable (u : Data)

def K (t : Nat) (c d : Bool) (i : Nat) :=
  (D^2 + u.pp t * u.pot (t+1) c d (child c i 0)) *
  (D^2 + u.pp t * u.pot (t+1) c d (child c i 1))

def back (t : Nat) (b c d : Bool) (i : Nat) : Bool :=
  let s := u.pot t b c i
  let k := u.K t c d i
  if i == root b then u.hit t * k ≤ s * D^4
  else if side b i then u.partner t * k ≤ s * D^4
  else k ≤ (s + D) * D^3

def num (t : Nat) (b c : Bool) (i : Nat) :=
  if i == root b then 0 else u.pp (t-1) * (u.pot t b c i + if side b i then 0 else D)

def den (t : Nat) (b c : Bool) (i : Nat) := D^2 + u.pp (t-1) * u.pot t b c i

def parents (t : Nat) (o a b : Bool) (i : Nat) :=
  let x := u.mass (t-1) o a b (par b i 0)
  let y := u.mass (t-1) o a b (par b i 1)
  if t ≤ 11 then
    if i == 0 || src a b i != 0 then 0 else max x y
  else x + y

def inc (t : Nat) (a b : Bool) (i : Nat) :=
  max (u.parents t false a b i) (u.parents t true a b i)

def forward (t : Nat) (a b c : Bool) (i : Nat) : Bool :=
  u.num t b c i * (u.inc t a b i + src a b i) ≤
    u.mass t a b c i * u.den t b c i

def charge (t : Nat) (a b c : Bool) (i : Nat) :=
  u.num t b c i * u.inc t a b i * u.partner t

end Data
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
