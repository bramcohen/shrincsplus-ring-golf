import Uniform2754HighSourceOrderedEventOrdForestTailNat

/-! Site and empty-gas checks for the auxiliary continuation. The last
date has a smaller site price. All other checks allow a multiplier of
three. The empty gas uses six to cover the run price as well. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
namespace Rows
variable (a : Rows)
def carry (t j : Nat) :=
  if t ≤ 41 then a.inc t j else a.inflow (t-42) j

def momLimit (t j : Nat) :=
  let n := (a.X t+34+2*j)%2049+1
  if 3 ≤ n && n ≤ 67 then late n else 12

def checkMom (t j : Nat) : Bool :=
  let k := if t == 45 then 19 else 30
  a.num t j * a.carry t j * a.partner t * k * 100000 ≤
    a.momLimit t j * a.den t j * D^2

def midAct (t c : Nat) :=
  let j := (1024*c)%2049
  let o := up (a.num t j * a.inc t j * a.partner t * (6*G)) (a.den t j * D^2)
  let k := if c == a.X t || c == (a.X t + 2)%2049 then 6*G else 0
  let f := if (c+4098-(a.T t+1023))%2049 < 4 then 6 else 1
  (o+k)*f
end Rows

def midGamma (h : Bool) (t : Nat) :=
  let a := (rows h).midAct t
  let b := sweep (fun i => a ((512+i)%2049)) 2048 0
  b.1 + up (a 511 * b.2.2) G

def checkMoment (h : Bool) (t : Nat) :=
  allBelow ((rows h).checkMom t) 2049 &&
  (if t ≤ 41 then midGamma h t ≤ 1000000002100 else true)

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem mc31 (h : Bool) : checkMoment h 31 = true := by
  cases h <;> decide +kernel
private theorem mc32 (h : Bool) : checkMoment h 32 = true := by
  cases h <;> decide +kernel
private theorem mc33 (h : Bool) : checkMoment h 33 = true := by
  cases h <;> decide +kernel
private theorem mc34 (h : Bool) : checkMoment h 34 = true := by
  cases h <;> decide +kernel
private theorem mc35 (h : Bool) : checkMoment h 35 = true := by
  cases h <;> decide +kernel
private theorem mc36 (h : Bool) : checkMoment h 36 = true := by
  cases h <;> decide +kernel
private theorem mc37 (h : Bool) : checkMoment h 37 = true := by
  cases h <;> decide +kernel
private theorem mc38 (h : Bool) : checkMoment h 38 = true := by
  cases h <;> decide +kernel
private theorem mc39 (h : Bool) : checkMoment h 39 = true := by
  cases h <;> decide +kernel
private theorem mc40 (h : Bool) : checkMoment h 40 = true := by
  cases h <;> decide +kernel
private theorem mc41 (h : Bool) : checkMoment h 41 = true := by
  cases h <;> decide +kernel
private theorem mc42 (h : Bool) : checkMoment h 42 = true := by
  cases h <;> decide +kernel
private theorem mc43 (h : Bool) : checkMoment h 43 = true := by
  cases h <;> decide +kernel
private theorem mc44 (h : Bool) : checkMoment h 44 = true := by
  cases h <;> decide +kernel
private theorem mc45 (h : Bool) : checkMoment h 45 = true := by
  cases h <;> decide +kernel

theorem moment_bounds (h : Bool) (i : Fin 15) : checkMoment h (i.val+31) = true := by
  have aux (n : Nat) (hn : n < 15) : checkMoment h (n+31) = true := by
    match n with
    | 0 => exact mc31 h
    | 1 => exact mc32 h
    | 2 => exact mc33 h
    | 3 => exact mc34 h
    | 4 => exact mc35 h
    | 5 => exact mc36 h
    | 6 => exact mc37 h
    | 7 => exact mc38 h
    | 8 => exact mc39 h
    | 9 => exact mc40 h
    | 10 => exact mc41 h
    | 11 => exact mc42 h
    | 12 => exact mc43 h
    | 13 => exact mc44 h
    | 14 => exact mc45 h
    | _+15 => omega
  exact aux i.val i.isLt

#print axioms moment_bounds
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
