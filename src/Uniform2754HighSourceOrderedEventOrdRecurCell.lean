import Uniform2754HighSourceOrderedEventOrdRecurPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur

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
    Dense.bounded (1,0,1) (a.be j) z ∧ Dense.bounded (8628/100000,1,1) (a.bo j) z))

def link (fallback : Bool) (c e : Cell) (k r n m : Bool) : Bool :=
  let j := k || r
  let z := e.vec n m
  let y := a.upper c k r
  let w := a.weight c k r n
  decide (Dense.stepOK y w (c.vec j n) z) &&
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input

def checks (a : Input) := a.scan true 69 && a.scan false 15 && a.flatChecks

def rows (i : Fin 31) (hill : Bool) : Bool :=
  checks ⟨i,hill,false,0⟩ && checks ⟨i,hill,false,6⟩ &&
  checks ⟨i,hill,true,0⟩ && checks ⟨i,hill,true,6⟩ &&
  checks ⟨i,hill,true,7⟩ && checks ⟨i,hill,true,8⟩ && checks ⟨i,hill,true,9⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
