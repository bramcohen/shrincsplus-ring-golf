import Uniform2754HighSourceOrderedEventOrdWordState
import Uniform2754HighSourceOrderedEventOrdForestGamma

/-! Three local backgrounds at date eleven, one thereafter. A word has
already been oriented so that the bit with zero-based index nine is set. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP

def height11 (b c : Bool) (n : Nat) :=
  if n == 34 then 100
  else if n == 36 then (if b then 78070 else if c then 73400 else 55700)
  else if n == 38 then 156100
  else if n == 40 then 79200
  else if n%2 == 1 && ((25 ≤ n && n ≤ 31) || (41 ≤ n && n ≤ 47)) then 76000
  else if n%2 == 1 && 9 ≤ n && n ≤ 63 then 1100 else 49

def bump11 (b c : Bool) (n : Nat) :=
  let j := if b then 8 else 4
  if n == j || n == j+3 then 96
  else if n == j+1 then 2280
  else if n == j+2 then (if !b && c then 2100 else 2280)
  else 49

def heightLater (n : Nat) :=
  if n%2 == 0 then (if 28 ≤ n && n ≤ 40 then 4500 else 65)
  else if n == 33 || n == 35 then 2200
  else if 27 ≤ n && n ≤ 41 then 150000
  else if 21 ≤ n && n ≤ 47 then 76000
  else if 5 ≤ n && n ≤ 63 then 1100 else 65

def cap (t : Nat) (a b c : Bool) (i : Nat) :=
  let r := (X a b + 34 + 2*i)%2049+1
  let w := (T b + 1031 + 2*i)%2049+1
  if r ≤ 69 then (if t == 11 then height11 b c r else heightLater r)
  else if t == 11 then (if w ≤ 15 then bump11 b c w else 49) else 65

def momCap (a b : Bool) (i : Nat) :=
  let n := (X a b + 34 + 2*i)%2049+1
  if 3 ≤ n && n ≤ 67 then late n else 12

def limit (t : Nat) :=
  match t with
  | 11 => 1036490000000
  | 12 => 1000640000000
  | 13 => 1000017040000
  | 14 => 1000000464000
  | 15 => 1000000015000
  | _ => 1000000003000

namespace Data
variable (u : Data)

def fits (t : Nat) (a b c : Bool) (i : Nat) : Bool :=
  u.charge t a b c i * u.kap t * 1000000 ≤ cap t a b c i * u.den t b c i * D^2 * G

def moment (t : Nat) (a b c : Bool) (i : Nat) : Bool :=
  u.charge t a b c i * (if t == 45 then 19 else 30) * 100000 ≤
    momCap a b i * u.den t b c i * D^2

def act (t k : Nat) (a b c : Bool) (z : Nat) :=
  let i := (1024*z)%2049
  let orphan := up (u.charge t a b c i * k) (u.den t b c i * D^2)
  let kid := if z == X a b || z == (X a b + 2)%2049 then k else 0
  let flag := if (z + 4098 - (T b + 1023))%2049 < 4 then 6 else 1
  (orphan + kid) * flag

def gamma (t k : Nat) (a b c : Bool) :=
  let f := u.act t k a b c
  let v := sweep (fun i => f ((512+i)%2049)) 2048 0
  v.1 + up (f 511 * v.2.2) G

def localCheck (t : Nat) (a b c : Bool) (i : Nat) : Bool :=
  (if t == 7 then seed a b i ≤ u.mass t a b c i else u.back t a b c i) &&
  (if 8 ≤ t && t ≤ 44 then u.forward t a b c i else true) &&
  (if 11 ≤ t && t ≤ 41 && (t != 11 || a) then u.fits t a b c i else true) &&
  (if 31 ≤ t then u.moment t a b c i else true)

def check (t : Nat) (a b c : Bool) : Bool :=
  allBelow (u.localCheck t a b c) 2049 &&
  (if 11 ≤ t && t ≤ 41 then u.gamma t (u.kap t) a b c ≤ limit t else true) &&
  (if 31 ≤ t then u.gamma t (6*G) a b c ≤ 1000000002200 else true)

end Data
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
