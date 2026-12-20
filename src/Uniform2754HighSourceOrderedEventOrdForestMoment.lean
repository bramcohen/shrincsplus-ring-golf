import Uniform2754HighSourceOrderedEventOrdKapFloor
import Uniform2754HighSourceOrderedEventOrdDateTransfer

/-! Auxiliary tail moment for parent dates 30 through 44.
The arithmetic follows OrdRecurData, OrdRecurPrice and OrdRecurCell,
with per-date run and window prices. The main kapF table is unchanged.
The three fields of ticks give the potential, incoming site multiplier
and run price in ten-millionths. Background bounds use millionths. The index n counts sites
remaining in a backwards sweep including the current site. The root zone
is centered at n=35. The child window runs from n=9 down to n=6. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment

structure Input where
  date : Fin 15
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

def late (n : ℕ) : ℕ :=
  if n < 3 || 67 < n then 65 else if n % 2 == 0 then 4000
  else if n == 35 || n == 33 then 2500
  else if 21 ≤ n && n ≤ 49 then 90000 else 1500

abbrev Vec := Dense.Vec
abbrev Mat := Bool → Bool → Vec
def up (x : ℚ) : ℚ :=
  ((x.num * 1000000000000 + x.den - 1) / x.den : ℤ) / (1000000000000:ℚ)

def step (u w y : ℚ) (z : Vec) : Vec :=
  (up ((z.1 + u*y*z.2.1)/w),up (y*z.2.2/w),up ((z.1+y*z.2.2)/w))

def mx (z v : Vec) : Vec := (max z.1 v.1,max z.2.1 v.2.1,max z.2.2 v.2.2)
def ratio (z v : Vec) := max (z.1/v.1) (max (z.2.1/v.2.1) (z.2.2/v.2.2))

namespace Input
variable (a : Input)

def busy := a.hit != 0
def ticks (i : Fin 15) : ℕ × ℕ × ℕ :=
  [(29519647,28825731,431096),(28825729,28140056,420842),(28140054,27462328,410706),
   (27462326,26792234,400685),(26792231,26129449,390773),(26129446,25473632,380965),
   (25473629,24824420,371256),(24824417,24181426,361640),(24181423,23544235,352110),
   (23544232,22912395,342661),(22912392,22285414,333284),(22285390,21662744,323961),
   (21662007,21043736,314344),(21018935,20325635,344820),(19540551,18928409,283066)].getD i.val (0,0,0)

def K (i : Fin 16) : ℚ :=
  if h : i.val < 15 then ((ticks ⟨i.val,h⟩).1 : ℚ)/10000000 else 1
def lam (i : Fin 16) : ℚ :=
  if i.val == 15 then 1 else K i * (if i.val == 14 then 118 else 104)/100

def k := K a.date.castSucc
def v : ℚ := ((ticks a.date).2.1 : ℚ)/10000000
def u : ℚ := ((ticks a.date).2.2 : ℚ)/10000000
def xi := K a.date.succ
def L := lam a.date.castSucc
def bg (_ : Input) : ℚ := 12/1000000
def eta (_ : Input) : ℚ := 99790/100000
def rate := a.eta * a.k
def extra := max a.rate 2
def cap := a.v + a.bg
def o : ℚ := if a.busy then 1/40 else 1
def q := up (1 + a.u*a.bg*a.o + 1/1000000000)
def disc : ℚ := if a.busy && !a.met then (1018/1000)/a.rate else 1

def env (root : Bool) (n : ℕ) : ℚ :=
  if root && 3 ≤ n && n ≤ 67 then (late n : ℚ)/1000000 else a.bg

def flag (root : Bool) (n : ℕ) : Flag :=
  if root then
    if n == 35 || n == 33 then .root
    else if !a.met && (n == 36 || n == 34 || n == 32) then .free else .any
  else if 6 ≤ n && n ≤ 9 then
    if !a.busy then .free else if a.met && n == a.hit then .kid else .any
  else .any

def Q : Vec := (1,a.o,1+a.bg*101/100)
def E := step a.u a.rate a.cap a.Q
def H : Vec :=
  let e := a.E
  let c := a.cap
  let t := a.rate
  let u : ℚ := a.u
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
        mx (step a.u (ww*a.rate) (near+a.cap) z) (step a.u (ww*a.rate*a.extra) (near+2*a.cap) z)
      else if j then step a.u (ww*a.rate) (near+a.cap) z else step a.u ww (near+a.bg) z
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
variable (a : Input)

def be (j : Bool) : ℚ := if j then 1 / min a.E.1 a.H.1 else 1
def bo (j : Bool) : ℚ :=
  if j then max (a.u*a.be true)
    (max (1 / min a.E.2.1 a.H.2.1) (1 / min a.E.2.2 a.H.2.2))
  else 1 / a.o

def low : ℚ := if a.met || a.busy then 104/100 else 1003/1000
def high : ℚ :=
  if a.met then (a.be true*a.H.1 + a.cap*a.bo true*a.H.2.2)/(a.rate*a.q)
  else max (a.be true + a.cap*a.bo true*a.Q.2.2)
    (a.be true * max a.E.1 a.H.1 + a.cap*a.bo true*max a.E.2.2 a.H.2.2) / a.rate

def forced (j n : Bool) : ℚ :=
  if j || a.busy then 100 else
  if a.met then (if n then 10 else 3)/1000 else
  25/100000

def quiet := a.low + (a.xi-1) * (3 * a.forced false false + a.forced false true)

def price (l r : Bool) :=
  let L := if l then a.small true else a.big true
  let R := if r then a.small false else a.big false
  L * R * (up (a.q^2049)) * a.extra^2 * (a.k/a.L)

def passes : Bool :=
  if a.met then
    if a.busy then
      decide (a.price true true * a.low * a.xi ≤ a.k) &&
      decide (a.price true false * a.low * a.eta^900 * a.xi ≤ a.k) &&
      decide (a.price false true * a.low * a.eta^900 * a.xi ≤ a.k) &&
      decide (a.price false false * max a.low a.high * a.eta^1800 * a.xi ≤ a.k)
    else decide (a.price true false * a.quiet ≤ a.k) &&
      decide (a.price false false * a.quiet * a.eta^900 ≤ a.k)
  else
    let B := a.price false false
    decide (B * a.xi * max a.low a.high * a.eta^1800 ≤ 1) &&
    if a.busy then
      decide (B * a.xi * a.low * a.eta^900 ≤ 1) &&
      decide (B * a.xi * a.low * a.eta^450 * a.disc ≤ 1) &&
      decide (B * a.xi * (a.k/a.L) * a.low * a.disc ≤ 1) &&
      decide (B * a.xi * a.low * a.disc^2 * (a.rate/a.extra)^2 ≤ 1)
    else decide (B * a.quiet ≤ 1)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment

/-- One site and its boundary data. A flag restricts the allowed occupancy,
not the set of endpoint vectors that must be nonnegative. -/
structure Cell where
  flag : Flag
  vec : Mat
  near : ℚ
  boost : ℚ
  disc : ℚ
  good : Bool

def Cell.allows (c : Cell) (k r : Bool) : Bool :=
  (r == (c.flag == .root)) && c.flag.ok (k || r)

def both (f : Bool → Bool) := f false && f true

theorem both_iff {f : Bool → Bool} : both f = true ↔ ∀ b, f b = true := by
  simp [both,Bool.forall_bool]

namespace Input
variable (a : Input)

def cost (fallback j : Bool) : ℚ :=
  if j then (if !a.met || fallback then a.high else 0) else a.low

def weight (c : Cell) (k r n : Bool) : ℚ :=
  c.boost * a.q * (if k then a.rate else 1) *
  (if r then (if k then a.extra else a.rate) else 1) *
  (if !(k || r) && n then c.disc else 1)

def upper (c : Cell) (k r : Bool) : ℚ :=
  c.near + (if k && r then 2*a.cap else if k || r then a.cap else a.bg)

def finish (c : Cell) (j n : Bool) : Bool :=
  let z := c.vec j n
  decide (0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2) &&
  (!c.good || decide (0 ≤ a.be j ∧ 0 ≤ a.bo j ∧
    Dense.bounded (1,0,1) (a.be j) z ∧ Dense.bounded (a.u,1,1) (a.bo j) z))

abbrev stepOK (u a w : ℚ) (v t : Vec) : Prop :=
  t.1 + u * a * t.2.1 ≤ w*v.1 ∧ a*t.2.2 ≤ w*v.2.1 ∧ t.1 + a*t.2.2 ≤ w*v.2.2

def link (fallback : Bool) (c e : Cell) (k r n m : Bool) : Bool :=
  let j := k || r
  let z := e.vec n m
  let y := a.upper c k r
  let w := a.weight c k r n
  decide (stepOK a.u y w (c.vec j n) z) &&
  (!c.good || decide (a.be j * z.1 + y * (a.bo j * z.2.2) ≤ a.cost fallback j * w ∧
    y * (a.bo j * z.2.2) ≤ a.forced j n * w))

def check (fallback : Bool) (c e : Cell) (f : Flag) : Bool :=
  decide (0 < c.boost) && (both fun j => both fun n => a.finish c j n) &&
  (both fun k => both fun r => !c.allows k r ||
    (both fun n => !e.flag.ok n || (both fun m => !f.ok m || a.link fallback c e k r n m)))

def flat (disc : ℚ) (good : Bool) : Cell := ⟨.any,a.base,0,1,disc,good⟩

def raw (root : Bool) (n : ℕ) : Cell :=
  ⟨a.flag root n,a.sweep root n,max 0 (a.env root n - a.bg),1,
    if root then 1 else a.disc, !root && !a.busy && 6 ≤ n && n ≤ 9⟩

def zone (root : Bool) (n : ℕ) : Cell :=
  if n == size root then
    {a.raw root n with boost := a.big root, vec := a.base}
  else a.raw root n

def scan (root : Bool) : ℕ → Bool
  | 0 => true
  | n+1 => a.check false (a.zone root (n+1)) (a.raw root n) (a.flag root (n-1)) && scan root n

def scaled (root : Bool) : Cell :=
  let v : Mat := fun j n =>
    let z := a.base j n
    let b := if j && n then a.big root else a.small root
    (b*z.1,b*z.2.1,b*z.2.2)
  ⟨.any,v,0,1,1,false⟩

def anchor (root : Bool) : Cell := ⟨.free,a.base,0,a.small root,1,true⟩

def edge (root : Bool) :=
  let v := a.scaled root
  let b := a.raw root (size root)
  a.check false v v .any && a.check false v b .any &&
  a.check false (a.anchor root) v .any && a.check false (a.anchor root) b .any &&
  a.check false b (a.raw root (size root-1)) .any

def flatChecks : Bool :=
  let b := a.flat 1 (!a.met)
  let w := a.flat a.disc (!a.met)
  let f := { b with flag := Flag.kid, good := true }
  a.check false b b .any && a.check false w w .any &&
  (!a.met || (a.edge true && (!a.busy || (a.edge false && a.check true f f .kid))))

end Input
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input

def checks (a : Input) := a.scan true 69 && a.scan false 15 && a.flatChecks

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
