import Uniform2754ChainRepairRoundFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open _root_.Alias29

def tick : Nat := 2^64

def resolution := tick * 1024

def share (g t : Nat) := if g≤t then tick else (t*tick+g-1)/g

def cold (r : Fin 7) (b : Bool) : Nat := if b then 2^(r.val+1)-1 else 2

def warm (s : Nat) (d : Fin 4) (r : Fin 7) (b : Bool) :=
  let l := min (if b then 10 else 9) (44-(s+d.val+1))
  (2:Nat)^(if b then r.val+2 else r.val+1) * 2^(10-l)

def edgeWarm (s : Nat) (d : Fin 4) := (2:Nat)^(10-min 9 (44-(s+d.val+1)))

abbrev Pay := Bool → Nat

def onePay (v : Pay) (i : Nat) :=
  v false * (if i=0 then 1 else 0) + v true * (if i=1 then 1 else 0)

def pairPay (v w : Pay) (i : Nat) :=
  w false * onePay v i + w true *
    (v false * (if i=1 then 1 else 0) + v true * (if i=2 then 1 else 0))

def cut (s : Nat) (d : Fin 4) := if s+d.val+1 ≤ 34 then 8 else 7

abbrev Choice := Fin 7 × Bool

/-- The four demand values are verified once per tier by the archive bridge. -/
abbrev Goals := Fin 4 → Nat

def quota (s : Nat) (g : Goals) (d : Fin 4) (n : Nat) :=
  g d - n*(2^(d.val+1)-2^(9-cut s d))

def due (J : Nat) (r : Fin 7) := 2^(9-(r.val+1))-2^(9-J)

def pay (s : Nat) (d : Fin 4) (g : Nat) (p : Choice) : Pay :=
  fun b => share g (due (cut s d) p.1) *
    (if b then warm s d p.1 p.2 else cold p.1 p.2 * 1024)

def initialPay (s : Nat) (d : Fin 4) : Pay :=
  fun b => if b then tick * edgeWarm s d else resolution

def scale := resolution^2

def single (v : Pay) (t i : Nat) := if t=1 then onePay v i * resolution else 0

def pair (v w : Pay) (t i : Nat) := if t=2 then pairPay v w i else 0

def sumChoices (s : Nat) (d : Fin 4) (f : Choice → Nat) :=
  FastRows.acc (fun i =>
    let j : Fin 7 := ⟨i%7,Nat.mod_lt i (by decide)⟩
    if i+1<cut s d then f (j,true)+f (j,false) else 0) 7

def payPair (s : Nat) (d : Fin 4) (g t i : Nat) (p : Choice) :=
  if g≤due (cut s d) p.1 then single (pay s d g p) t i else
    sumChoices s d (fun u => pair (pay s d g p)
      (pay s d (g-due (cut s d) p.1) u) t i)

def slot (s : Nat) (d : Fin 4) (g t i : Nat) :=
  if g=0 then (if t=0 ∧ i=0 then scale else 0)
  else single (initialPay s d) t i + sumChoices s d (payPair s d g t i)

def coef (s : Nat) (g : Goals) (d : Fin 4) (a t i : Nat) :=
  slot s d (quota s g d a) t i

def factorialRate := scale ^ 4

def descendInt (s : Nat) (g : Goals) (b r : Nat) : List (Fin 4) → Nat → Nat → Nat → Nat
  | [],_,j,l => if j=b ∧ l=r then 1 else 0
  | d::ds,a,j,l =>
    if b<j ∨ r<l ∨ j+2*(ds.length+1)<b then 0
    else FastRows.acc (fun t => FastRows.acc
      (fun i => coef s g d a t i * descendInt s g b r ds (a+t) (j+t) (l+i)) (t+1)) 3

def slots (m : Nat) := ([0,1,2,3] : List (Fin 4)).filter (bits m)

def factor (s : Nat) (g : Goals) (a m b r : Nat) :=
  descendInt s g b r (slots m) a 0 0 * scale^(4-(slots m).length)

def directLag (d : Nat) := min 9 (44-d)

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (n-j)*falling n j

def radixFee (s : Nat) : Nat := 2^directLag (s+4)

def reuse (s a : Nat) (X : Nat → Nat) (h : Nat) :=
  FastRows.acc (fun i => FastEnd.comb a i * X (i+h) * radixFee s^(a-i)) (a+1)

def shift (s a h : Nat) (X : Nat → Nat) (j l : Nat) :=
  falling h j * reuse s a X (l+(h-j))

open Banks

def minor (F : Nat → Nat → Nat) :=
  FastRows.acc (fun j => FastRows.acc (F j) (j+1)) 9

def denom (s a : Nat) := radixFee s ^ a * factorialRate

def bundle (s a h : Nat) (T : Sheet) (X : Nat → Nat) :=
  minor (fun j l => shift s a h X j l * T j l)

def individual (s : Nat) (g : Goals) (N a : Nat) (X : Sheet) : Page :=
  fun i m => bundle s (a-i) (N-a) (factor s g a m) (X i) * radixFee s^i

def high (n a : Nat) := if a<16 then a else n

def low (a : Nat) := if a<16 then a else 16

def maxStore (a : Nat) (X : Sheet) (j : Nat) := maxN (fun i => X i j) (a+1)

def maxBill (s : Nat) (g : Goals) (lo hi : Nat) (j l : Nat) :=
  maxN (fun b => maxN (fun m => factor s g (lo+b) m j l) 16) (hi-lo+1)

def large (n s : Nat) (g : Goals) (X : Sheet) (a h : Nat) :=
  let A := high n a
  bundle s A h (maxBill s g (low a) A) (maxStore A X)

namespace Banks
variable (A : Banks)

def small (j : Fin 11) (g : Goals) (X : Sheet) : Profile :=
  fun N k d =>
    let a := k+d
    let s := 4*j.val
    A.totalPrice (mode j 5 a) k d (denom s a) (individual s g N a X)

def tab (n : Nat) (j : Fin 11) (g : Goals) (X : Sheet) : Profile :=
  fun N k d =>
    let a := k+d
    let s := 4*j.val
    if a<9 then A.small j g X N k d
    else 6^d * ceilQ (large n s g X a (N-a)) (denom s (high n a))
end Banks

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
