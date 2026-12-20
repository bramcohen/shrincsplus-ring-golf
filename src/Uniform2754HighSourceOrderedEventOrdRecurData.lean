import Uniform2754HighSourceOrderedEventOrdKapFloor
import Uniform2754HighSourceOrderedEventOrdDateTransfer

/-! Compact background bounds in millionths. The index n counts sites
remaining in a backwards sweep including the current site. The root zone
is centered at n=35. The child window runs from n=9 down to n=6. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur

structure Input where
  date : Fin 31
  hill : Bool
  met : Bool
  hit : ℕ -- 0 means quiet, otherwise the occupied site in 6..9

inductive Flag where
  | any | free | kid | root
  deriving DecidableEq

def Flag.ok (f : Flag) (b : Bool) : Bool :=
  match f with
  | .any => true
  | .free => !b
  | _ => b

def height (hill : Bool) (n : ℕ) : ℕ :=
  if hill then
    if n == 40 then 1110 else if n == 38 then 93500 else if n == 36 then 48530
    else if n % 2 == 1 && 41 ≤ n && n ≤ 47 then 76000
    else if n % 2 == 1 && 13 ≤ n && n ≤ 31 then 1100 else 49
  else
    if n == 38 then 153851 else if n == 36 then 78015 else if n == 40 then 672
    else if n % 2 == 1 && 25 ≤ n && n ≤ 31 then 75869
    else if n % 2 == 1 && 41 ≤ n && n ≤ 55 then 1090 else 49

def late (n : ℕ) : ℕ :=
  if n < 3 || 67 < n then 65 else if n % 2 == 0 then 4000
  else if n == 35 || n == 33 then 2500
  else if 21 ≤ n && n ≤ 49 then 90000 else 1500

def bump (hill : Bool) (n : ℕ) : ℕ :=
  if hill then (if 4 ≤ n && n ≤ 7 then 1350 else 49)
  else if n == 10 then 1771 else if n == 9 then 2243 else 49

abbrev Vec := Dense.Vec
abbrev Mat := Bool → Bool → Vec
def up (x : ℚ) : ℚ :=
  ((x.num * 1000000000000 + x.den - 1) / x.den : ℤ) / (1000000000000:ℚ)

def step (w y : ℚ) (z : Vec) : Vec :=
  (up ((z.1 + (8628/100000)*y*z.2.1)/w),up (y*z.2.2/w),up ((z.1+y*z.2.2)/w))

def mx (z v : Vec) : Vec := (max z.1 v.1,max z.2.1 v.2.1,max z.2.2 v.2.2)
def ratio (z v : Vec) := max (z.1/v.1) (max (z.2.1/v.2.1) (z.2.2/v.2.2))

namespace Input
variable (a : Input)

def busy := a.hit != 0
def k := kapF a.date.castSucc
def v := kapF a.date.succ
def bg : ℚ := (if a.date.val == 0 && !a.met then 49 else 65) / 1000000
def eta : ℚ := (if a.met then 99780 else if a.busy then 99790 else 99845) / 100000
def rate := a.eta * a.k
def extra := max a.rate 2
def cap := a.v + a.bg
def o : ℚ := if a.busy then 1/40 else 1
def q := up (1 + (8628/100000)*a.bg*a.o + 1/1000000000)
def disc : ℚ := if a.busy && !a.met then (1018/1000)/a.rate else 1

def env (root : Bool) (n : ℕ) : ℚ :=
  let y := if a.date.val == 0 then (if root then height a.hill n else bump a.hill n)
           else if root then late n else 65
  (y : ℚ) / 1000000

def flag (root : Bool) (n : ℕ) : Flag :=
  if root then
    if n == 35 || n == 33 then .root
    else if !a.met && (n == 36 || n == 34 || n == 32) then .free else .any
  else if 6 ≤ n && n ≤ 9 then
    if !a.busy then .free else if a.met && n == a.hit then .kid else .any
  else .any

def Q : Vec := (1,a.o,1+a.bg*101/100)
def E := step a.rate a.cap a.Q
def H : Vec :=
  let e := a.E
  let c := a.cap
  let t := a.rate
  let u : ℚ := 8628/100000
  let h2 := (if a.met then max (up ((e.1+u*c*e.2.1)/t/(t-c))) (up ((e.1+c*e.2.2)/t))
             else up (e.1/(t-c))) + 1/1000000000
  let h1 := up (c*h2/t)
  let h0 := if a.met then up (max ((e.1+u*c*e.2.1)/t) (u*c*h1/(t-1)))
            else up ((e.1+u*c*h1)/t)
  (h0,h1,h2)

def base : Mat := fun j n => if j then (if n then a.H else a.E) else a.Q

def back (root : Bool) (n : ℕ) (after : Mat) : Mat := fun j h =>
  if (a.flag root n).ok j && (a.flag root (n-1)).ok h then
    let ww := a.q * (if !root && !j && h then a.disc else 1)
    let near := max 0 (a.env root n - a.bg)
    let act := fun (z : Vec) =>
      if a.flag root n == .root then
        mx (step (ww*a.rate) (near+a.cap) z) (step (ww*a.rate*a.extra) (near+2*a.cap) z)
      else if j then step (ww*a.rate) (near+a.cap) z else step ww (near+a.bg) z
    let l := after h false
    let r := after h true
    let f := a.flag root (n-2)
    let z := if !f.ok true then act l else if !f.ok false then act r
             else if a.met then mx (act l) (act r) else act (mx l r)
    if !root && !a.busy && (!a.met || (6 ≤ n && n ≤ 9)) then mx z (a.base j h) else z
  else a.base j h

def sweep (root : Bool) : ℕ → Mat
  | 0 => a.base
  | n+1 => a.back root (n+1) (sweep root n)

def size (root : Bool) : ℕ := if root then 69 else 15

def gain (root j h : Bool) := ratio (a.sweep root (size root) j h) (a.base j h)
def partialGain (root : Bool) := max (a.gain root false false)
  (max (a.gain root false true) (a.gain root true false))
def big (root : Bool) := up (max (a.partialGain root) (a.gain root true true))
def small (root : Bool) :=
  max (up (a.partialGain root))
    (max (up (a.big root * (a.H.1 + a.bg*a.H.2.2*101/100))) (up (a.bg*a.H.2.2*a.big root/a.o)))

end Input
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
