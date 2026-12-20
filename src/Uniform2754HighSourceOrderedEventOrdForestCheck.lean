/-! Natural-number checks for fixed-point forest rows. Each row uses
64-bit fields. No width assumption is needed for soundness because we
check the decoded values themselves. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert

def D : Nat := 10^14
def digit (v i : Nat) := (v >>> (64*i)) % 18446744073709551616

structure Rows where
  bits : Nat → Bool
  hill : Bool
  pot : Nat → Nat
  mass : Nat → Nat
  pp : Nat → Nat
  hit : Nat → Nat
  partner : Nat → Nat
  kap : Nat → Nat

def height (hill : Bool) (n : Nat) : Nat :=
  if hill then
    if n == 40 then 1110 else if n == 38 then 93500 else if n == 36 then 48530
    else if n % 2 == 1 && 41 ≤ n && n ≤ 47 then 76000
    else if n % 2 == 1 && 13 ≤ n && n ≤ 31 then 1100 else 49
  else
    if n == 38 then 153851 else if n == 36 then 78015 else if n == 40 then 672
    else if n % 2 == 1 && 25 ≤ n && n ≤ 31 then 75869
    else if n % 2 == 1 && 41 ≤ n && n ≤ 55 then 1090 else 49

def late (n : Nat) : Nat :=
  if n < 3 || 67 < n then 65 else if n % 2 == 0 then 4000
  else if n == 35 || n == 33 then 2500
  else if 21 ≤ n && n ≤ 49 then 90000 else 1500

def bump (hill : Bool) (n : Nat) : Nat :=
  if hill then (if 4 ≤ n && n ≤ 7 then 1350 else 49)
  else if n == 10 then 1771 else if n == 9 then 2243 else 49

namespace Rows
variable (a : Rows)
def root (t : Nat) := if a.bits (t-1) then 2048 else 1
def side (t i : Nat) :=
  i == (a.root t + 1024) % 2049 || i == (a.root t + 1025) % 2049
def child (t i j : Nat) := (2*i+j+2049-(a.bits t).toNat)%2049
def par (t i j : Nat) := ((i+(a.bits (t-1)).toNat+2049-j)*1025)%2049
def S (t i : Nat) := digit (a.pot t) i
def M (t i : Nat) := digit (a.mass t) i
def X (t : Nat) := (2*(2049-a.child (t-1) (a.root (t-1)) 1))%2049
def T (t : Nat) := (2*(2049-a.root t))%2049
def cap (t i : Nat) :=
  let r := (a.X t + 34 + 2*i)%2049+1
  let w := (a.T t + 1031 + 2*i)%2049+1
  if r ≤ 69 then (if t == 11 then height a.hill r else late r)
  else if w ≤ 15 then (if t == 11 then bump a.hill w else 65)
  else if t == 11 then 49 else 65

def K (t i : Nat) :=
  (D^2 + a.pp t * a.S (t+1) (a.child t i 0)) *
  (D^2 + a.pp t * a.S (t+1) (a.child t i 1))

def back (t i : Nat) : Bool :=
  if i == a.root t then a.hit t * a.K t i ≤ a.S t i * D^4
  else if a.side t i then a.partner t * a.K t i ≤ a.S t i * D^4
  else a.K t i ≤ (a.S t i + D) * D^3

def num (t i : Nat) :=
  if i == a.root t then 0 else if t < 8 then 1 else
  a.pp (t-1) * (a.S t i + if a.side t i then 0 else D)
def den (t i : Nat) :=
  if t < 8 then 1 else D^2 + a.pp (t-1)*a.S t i
def inc (t i : Nat) :=
  a.M (t-1) (a.par t i 0) + a.M (t-1) (a.par t i 1)
def src (t i : Nat) :=
  (if a.par t i 0 == a.root (t-1) then D else 0) +
  (if a.par t i 1 == a.root (t-1) then D else 0)
def forward (t i : Nat) : Bool :=
  a.num t i * (a.inc t i + a.src t i) ≤ a.M t i * a.den t i
def fits (t i : Nat) : Bool :=
  a.num t i * a.inc t i * a.partner t * a.kap t * 1000000 ≤
    a.cap t i * a.den t i * D^2 * 10^12

def check (t i : Nat) :=
  (if 8 ≤ t then a.back t i else true) &&
  (if t ≤ 41 then a.forward t i else true) &&
  (if 11 ≤ t && t ≤ 41 then a.fits t i else true)
end Rows

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem allBelow_spec {f : Nat → Bool} {n : Nat} (h : allBelow f n = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
